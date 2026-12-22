#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""others/tp12/search_models.py — B83

1921 年版 p.135 の公理 (iii.) の印刷の 4 本を等式として満たす有限の構造を探す。

    第 1 行  ¬(a + b) = ā·b̄      (横線は a + b の全体の否定と読む。台帳 ch12-018 の備考)
    第 2 行  a·a = a
    第 3 行  ¬¬a = a
    第 4 行  a·b + ā·b = b

第 1 行と第 3 行から a + b = ¬(ā·b̄) が出る (Lean の側の TP12.Printed4.add_eq) ので、
探すのは台 {0, …, n−1}、否定の表 N (対合)、積の表 M だけでよい。和は M と N から決まる。
残る条件は
    M[a][a] = a,    M[N[M[a][b]]][N[M[N[a]][b]]] = N[b]

**このスクリプトは探すだけで、検査ではない。** 見つけた表は
others/tp12/axiom_iii_printed_four.lean に書き写し、Lean の側で `decide` により独立に検査する。

使い方 (リポジトリの根から):
    python3 -I -B others/tp12/search_models.py list            # 探す等式の一覧
    python3 -I -B others/tp12/search_models.py census 4        # 台の大きさ 1〜4 の全数と、等式ごとの破れる数
    python3 -I -B others/tp12/search_models.py models 3            # 台の大きさ 3 の構造を全部、破れる等式と並べて出す
    python3 -I -B others/tp12/search_models.py show assoc4         # Lean の側に書き写した表 (projR・comm3・assoc4) の 1 つ
    python3 -I -B others/tp12/search_models.py find mul_assoc 5
        # 印刷の 4 本を満たし mul_assoc を破る構造を、台の大きさ 1〜5 の順に探して最初の 1 つを出す
    python3 -I -B others/tp12/search_models.py find distrib_l 5 --keep mul_comm,mul_assoc
        # 加えて mul_comm と mul_assoc は満たすものに限る
    python3 -I -B others/tp12/search_models.py find mul_assoc 6 --limit 2000000
        # 枝の数に上限を付ける (上限に達した大きさは「打ち切り」と出る。「無い」ではない)

    python3 -I -B others/tp12/search_models.py find mul_idem 3 --no-line2
        # 第 2 行 a·a = a を課さず (第 1・3・4 行だけ)、mul_idem (= 第 2 行) を破る構造を探す
    python3 -I -B others/tp12/search_models.py rel cong_mul 3 --fail cong_add
        # 関係 E の構造 (Lean の側の TP12.PrintedRel) を探す: 印刷の 4 本を E の言明として満たし、
        # symm・trans・cong_mul・cong_neg ((E2)(E3)(E4)(E6)) のうち cong_mul 以外の 3 つを満たし、
        # cong_mul と --fail に挙げた条件 (refl・cong_add = (E1)(E5)) を破るものを、
        # 台の大きさ 1〜3 の順に全部調べて最初の 1 つを出す
    python3 -I -B others/tp12/search_models.py relshow relNoCongMul
        # Lean の側に書き写した関係の構造 (relNoSymm・relNoTrans・relNoCongMul・relNoCongNeg) の 1 つ

出力の表は Lean の側の書き方 (行 = 左の因子、列 = 右の因子) に合わせてある。
"""
import itertools
import sys

# ---------------------------------------------------------------- 等式の一覧
# 各等式は (変数の数, 左辺, 右辺)。項は m (積)・p (和)・n (否定) で書く。
IDENTITIES = {
    # 交換
    "mul_comm":   (2, lambda m, p, n, a, b: m(a, b),            lambda m, p, n, a, b: m(b, a)),
    "add_comm":   (2, lambda m, p, n, a, b: p(a, b),            lambda m, p, n, a, b: p(b, a)),
    # 結合
    "mul_assoc":  (3, lambda m, p, n, a, b, c: m(m(a, b), c),   lambda m, p, n, a, b, c: m(a, m(b, c))),
    "add_assoc":  (3, lambda m, p, n, a, b, c: p(p(a, b), c),   lambda m, p, n, a, b, c: p(a, p(b, c))),
    # 分配
    "distrib_l":  (3, lambda m, p, n, a, b, c: m(a, p(b, c)),   lambda m, p, n, a, b, c: p(m(a, b), m(a, c))),
    "distrib_r":  (3, lambda m, p, n, a, b, c: m(p(a, b), c),   lambda m, p, n, a, b, c: p(m(a, c), m(b, c))),
    "distrib_dl": (3, lambda m, p, n, a, b, c: p(a, m(b, c)),   lambda m, p, n, a, b, c: m(p(a, b), p(a, c))),
    "distrib_dr": (3, lambda m, p, n, a, b, c: p(m(a, b), c),   lambda m, p, n, a, b, c: m(p(a, c), p(b, c))),
    # 吸収 (8 つの形)
    "abs_a_ab":   (2, lambda m, p, n, a, b: p(a, m(a, b)),      lambda m, p, n, a, b: a),
    "abs_a_ba":   (2, lambda m, p, n, a, b: p(a, m(b, a)),      lambda m, p, n, a, b: a),
    "abs_ab_a":   (2, lambda m, p, n, a, b: p(m(a, b), a),      lambda m, p, n, a, b: a),
    "abs_ba_a":   (2, lambda m, p, n, a, b: p(m(b, a), a),      lambda m, p, n, a, b: a),
    "abs_m_a_ab": (2, lambda m, p, n, a, b: m(a, p(a, b)),      lambda m, p, n, a, b: a),
    "abs_m_a_ba": (2, lambda m, p, n, a, b: m(a, p(b, a)),      lambda m, p, n, a, b: a),
    "abs_m_ab_a": (2, lambda m, p, n, a, b: m(p(a, b), a),      lambda m, p, n, a, b: a),
    "abs_m_ba_a": (2, lambda m, p, n, a, b: m(p(b, a), a),      lambda m, p, n, a, b: a),
    # a·ā、a + ā が a によらないこと
    "contra_const": (2, lambda m, p, n, a, b: m(a, n(a)),       lambda m, p, n, a, b: m(b, n(b))),
    "exmid_const":  (2, lambda m, p, n, a, b: p(a, n(a)),       lambda m, p, n, a, b: p(b, n(b))),
    # a·ā = ā·a
    "contra_comm":  (1, lambda m, p, n, a: m(a, n(a)),          lambda m, p, n, a: m(n(a), a)),
    # 第 4 行の積の因子を入れ替えた形 ba + bā = b
    "line4_swap":   (2, lambda m, p, n, a, b: p(m(b, a), m(b, n(a))), lambda m, p, n, a, b: b),
    # 冪等。mul_idem は第 2 行そのもの (--no-line2 を付けたときだけ破れうる)
    "mul_idem":     (1, lambda m, p, n, a: m(a, a),             lambda m, p, n, a: a),
    "add_idem":     (1, lambda m, p, n, a: p(a, a),             lambda m, p, n, a: a),
}


# Lean の側 (axiom_iii_printed_four.lean § 5) に書き写した表: 名前 -> (台の大きさ, 否定の表, 積の表)
KNOWN = {
    "projR":  (2, [1, 0], [[0, 1], [0, 1]]),
    "comm3":  (3, [1, 0, 2], [[0, 2, 0], [2, 1, 1], [0, 1, 2]]),
    "assoc4": (4, [1, 0, 3, 2], [[0, 0, 0, 3], [0, 1, 2, 3], [0, 1, 2, 3], [0, 3, 3, 3]]),
}


class Undefined(Exception):
    """積の表のまだ決めていない欄を引いた。"""

    def __init__(self, cell):
        self.cell = cell


def involutions(n):
    """n 点の上の対合を、共役で同じものを除いて並べる (入れ替える対の数 k だけで決まる)。"""
    for k in range(n // 2, -1, -1):
        N = list(range(n))
        for i in range(k):
            N[2 * i], N[2 * i + 1] = 2 * i + 1, 2 * i
        yield N


def search(n, N, keep, limit=None, line2=True):
    """印刷の 4 本と keep の等式を満たす積の表を全部出す (生成器)。
    line2=False のときは第 2 行 a·a = a を課さない (第 1・3・4 行だけ)。

    枝の選び方: 条件の実例を順に評価し、最初に引いた未定の欄で枝分かれする。
    limit を越えたら StopIteration の代わりに LimitReached を投げる。
    """
    M = [[None] * n for _ in range(n)]
    if line2:
        for a in range(n):
            M[a][a] = a      # 第 2 行
    count = [0]

    def m(a, b):
        v = M[a][b]
        if v is None:
            raise Undefined((a, b))
        return v

    def neg(a):
        return N[a]

    def p(a, b):
        return N[m(N[a], N[b])]

    insts = []
    # 第 4 行 (和を ¬(ā·b̄) に直した形)
    for a in range(n):
        for b in range(n):
            insts.append((lambda a=a, b=b: m(N[m(a, b)], N[m(N[a], b)]) == N[b]))
    for name in keep:
        k, lhs, rhs = IDENTITIES[name]
        for args in itertools.product(range(n), repeat=k):
            insts.append((lambda args=args, lhs=lhs, rhs=rhs:
                          lhs(m, p, neg, *args) == rhs(m, p, neg, *args)))

    def step():
        """('bad', None)・('cell', 欄)・('done', None) のどれかを返す。"""
        first = None
        for f in insts:
            try:
                if not f():
                    return "bad", None
            except Undefined as u:
                if first is None:
                    first = u.cell
        if first is not None:
            return "cell", first
        for a in range(n):
            for b in range(n):
                if M[a][b] is None:
                    return "cell", (a, b)
        return "done", None

    def rec():
        count[0] += 1
        if limit is not None and count[0] > limit:
            raise LimitReached()
        st, cell = step()
        if st == "bad":
            return
        if st == "done":
            yield [row[:] for row in M]
            return
        a, b = cell
        for v in range(n):
            M[a][b] = v
            yield from rec()
        M[a][b] = None

    yield from rec()


class LimitReached(Exception):
    pass


def fails(n, N, M, name):
    """等式 name を破る実例 (変数の値の組) を返す。破れなければ None。"""
    def m(a, b):
        return M[a][b]

    def neg(a):
        return N[a]

    def p(a, b):
        return N[M[N[a]][N[b]]]

    k, lhs, rhs = IDENTITIES[name]
    for args in itertools.product(range(n), repeat=k):
        if lhs(m, p, neg, *args) != rhs(m, p, neg, *args):
            return args
    return None


def show(n, N, M):
    print("  n   =", n)
    print("  neg =", N)
    print("  mul =", M)
    add = [[N[M[N[a]][N[b]]] for b in range(n)] for a in range(n)]
    print("  add =", add)


def cmd_census(nmax):
    for n in range(1, nmax + 1):
        for N in involutions(n):
            total = 0
            broken = {name: 0 for name in IDENTITIES}
            for M in search(n, N, []):
                total += 1
                for name in IDENTITIES:
                    if fails(n, N, M, name) is not None:
                        broken[name] += 1
            print("n=%d neg=%s 構造の数=%d" % (n, N, total))
            print("   破れる数: " + ", ".join("%s=%d" % kv for kv in broken.items()))


def cmd_models(n):
    """台の大きさ n の構造を全部、破れる等式の名前と並べて出す。"""
    for N in involutions(n):
        for M in search(n, N, []):
            show(n, N, M)
            print("  破れる: " + ", ".join(
                "%s%s" % (name, fails(n, N, M, name))
                for name in IDENTITIES if fails(n, N, M, name) is not None))
            print("  満たす: " + ", ".join(
                name for name in IDENTITIES if fails(n, N, M, name) is None))
            print()


def cmd_find(target, nmax, keep, limit, line2=True):
    base = "印刷の 4 本" if line2 else "印刷の第 1・3・4 行 (第 2 行は課さない)"
    for n in range(1, nmax + 1):
        for N in involutions(n):
            try:
                for M in search(n, N, keep, limit, line2):
                    w = fails(n, N, M, target)
                    if w is not None:
                        print("見つかった: %s を破る (実例 %s)、満たす: %s%s" % (
                            target, w, base, "".join(" + " + k for k in keep)))
                        show(n, N, M)
                        return 0
                print("n=%d neg=%s: 無い (全部調べた)" % (n, N))
            except LimitReached:
                print("n=%d neg=%s: 打ち切り (枝 %d 本まで。無いとは言えない)" % (n, N, limit))
    return 1


# ---------------------------------------------------------------- 関係 E の構造
# 印刷の 4 本を、関係 E (E x y は (x ≡ y)/h = 1 の読み) の言明として満たす構造
# (Lean の側の TP12.PrintedRel) を探す。台 {0, …, n−1}、E・否定・積・和の表を全部調べる。
REL_CONDS = ("symm", "trans", "cong_mul", "cong_neg")     # (E2) (E3) (E4) (E6)
REL_FAILS = ("refl", "cong_add")                          # (E1) (E5)


def rel_search(n, drop, fail):
    """印刷の 4 本と、REL_CONDS のうち drop 以外を満たし、drop と fail の条件を破る構造を出す (生成器)。

    出すのは (E, 否定, 積, 和) の表。E[x][y] は真偽。
    """
    R = range(n)
    pairs = [(x, y) for x in R for y in R]
    for bits in range(1 << (n * n)):
        E = [[bool(bits >> (x * n + y) & 1) for y in R] for x in R]
        symm = all(E[y][x] for x, y in pairs if E[x][y])
        trans = all(E[x][z] for x, y in pairs if E[x][y] for z in R if E[y][z])
        if drop != "symm" and not symm:
            continue
        if drop != "trans" and not trans:
            continue
        refl = all(E[x][x] for x in R)
        if "refl" in fail and refl:
            continue
        rel = [(x, y) for x, y in pairs if E[x][y]]
        for N in itertools.product(R, repeat=n):
            if not all(E[N[N[a]]][a] for a in R):                    # 第 3 行
                continue
            cneg = all(E[N[x]][N[y]] for x, y in rel)
            if drop != "cong_neg" and not cneg:
                continue
            diag = [[v for v in R if E[v][a]] for a in R]            # 第 2 行
            if any(not d for d in diag):
                continue
            off = [(a, b) for a, b in pairs if a != b]
            for dv in itertools.product(*diag):
                for ov in itertools.product(R, repeat=len(off)):
                    M = [[None] * n for _ in R]
                    for a in R:
                        M[a][a] = dv[a]
                    for (a, b), v in zip(off, ov):
                        M[a][b] = v
                    cmul = all(E[M[a][b]][M[a2][b2]] for a, a2 in rel for b, b2 in rel)
                    if drop != "cong_mul" and not cmul:
                        continue
                    ok = {"symm": symm, "trans": trans, "cong_mul": cmul, "cong_neg": cneg}
                    if drop in ok and ok[drop]:
                        continue
                    # 和の表: 第 1 行と第 4 行は欄ごとの条件になる
                    allowed = [[set(x for x in R if E[N[x]][M[N[a]][N[b]]]) for b in R] for a in R]
                    for a, b in pairs:
                        c, d = M[a][b], M[N[a]][b]
                        allowed[c][d] &= set(x for x in R if E[x][b])
                    if any(not allowed[a][b] for a, b in pairs):
                        continue
                    A = [[min(allowed[a][b]) for b in R] for a in R]
                    if "cong_add" in fail:
                        hit = None
                        for a, a2 in rel:
                            for b, b2 in rel:
                                for x in sorted(allowed[a][b]):
                                    for y in sorted(allowed[a2][b2]):
                                        if (a, b) == (a2, b2) and x != y:
                                            continue
                                        if not E[x][y] and hit is None:
                                            hit = (a, b, x, a2, b2, y)
                        if hit is None:
                            continue
                        a, b, x, a2, b2, y = hit
                        A[a][b] = x
                        A[a2][b2] = y
                    yield E, list(N), M, A


def rel_report(n, E, N, M, A):
    """関係の構造の表と、条件ごとの成否を出す。"""
    R = range(n)
    pairs = [(x, y) for x in R for y in R]
    rel = [(x, y) for x, y in pairs if E[x][y]]
    print("  n   =", n)
    print("  E   =", [["true" if E[x][y] else "false" for y in R] for x in R])
    print("  neg =", N)
    print("  mul =", M)
    print("  add =", A)
    checks = {
        "line1": all(E[N[A[a][b]]][M[N[a]][N[b]]] for a, b in pairs),
        "line2": all(E[M[a][a]][a] for a in R),
        "line3": all(E[N[N[a]]][a] for a in R),
        "line4": all(E[A[M[a][b]][M[N[a]][b]]][b] for a, b in pairs),
        "refl (E1)": all(E[x][x] for x in R),
        "symm (E2)": all(E[y][x] for x, y in rel),
        "trans (E3)": all(E[x][z] for x, y in rel for z in R if E[y][z]),
        "cong_mul (E4)": all(E[M[a][b]][M[a2][b2]] for a, a2 in rel for b, b2 in rel),
        "cong_add (E5)": all(E[A[a][b]][A[a2][b2]] for a, a2 in rel for b, b2 in rel),
        "cong_neg (E6)": all(E[N[x]][N[y]] for x, y in rel),
        "a + a ≡ a": all(E[A[a][a]][a] for a in R),
        "a + b ≡ ¬(āb̄)": all(E[A[a][b]][N[M[N[a]][N[b]]]] for a, b in pairs),
        "¬(ab) ≡ ā + b̄": all(E[N[M[a][b]]][A[N[a]][N[b]]] for a, b in pairs),
        "āb + ab ≡ b": all(E[A[M[N[a]][b]][M[a][b]]][b] for a, b in pairs),
        "(a + b)(ā + b) ≡ b": all(E[M[A[a][b]][A[N[a]][b]]][b] for a, b in pairs),
    }
    print("  満たす: " + ", ".join(k for k, v in checks.items() if v))
    print("  破れる: " + ", ".join(k for k, v in checks.items() if not v))


# Lean の側 (axiom_iii_printed_four.lean § 5) に書き写した関係の構造:
# 名前 -> (台の大きさ, E の表, 否定の表, 積の表, 和の表)
T, F = True, False
REL_KNOWN = {
    "relNoSymm":    (3, [[T, F, T], [F, T, F], [F, F, F]], [0, 1, 0],
                     [[0, 1, 0], [0, 1, 0], [0, 1, 0]], [[0, 1, 0], [2, 1, 0], [0, 1, 0]]),
    "relNoTrans":   (2, [[T, T], [T, F]], [0, 0],
                     [[0, 0], [0, 0]], [[0, 1], [1, 0]]),
    "relNoCongMul": (3, [[T, T, F], [T, T, F], [F, F, T]], [1, 0, 2],
                     [[0, 2, 0], [2, 0, 1], [0, 0, 2]], [[0, 2, 0], [2, 0, 0], [0, 0, 2]]),
    "relNoCongNeg": (3, [[T, T, F], [T, T, F], [F, F, T]], [0, 2, 1],
                     [[0, 0, 2], [0, 0, 2], [0, 0, 2]], [[0, 1, 0], [2, 1, 0], [0, 1, 2]]),
}


def cmd_rel(drop, nmax, fail):
    if drop not in REL_CONDS or any(f not in REL_FAILS for f in fail):
        print("drop は %s のどれか、--fail は %s から" % ("・".join(REL_CONDS), "・".join(REL_FAILS)))
        return 2
    for n in range(1, nmax + 1):
        for E, N, M, A in rel_search(n, drop, fail):
            print("見つかった: 印刷の 4 本と、%s 以外の 3 つを満たし、%s%s を破る" % (
                drop, drop, "".join("・" + f for f in fail)))
            rel_report(n, E, N, M, A)
            return 0
        print("n=%d: 無い (全部調べた)" % n)
    return 1


def main(argv):
    if len(argv) >= 2 and argv[1] == "list":
        for name in IDENTITIES:
            print(name)
        return 0
    if len(argv) >= 3 and argv[1] == "census":
        cmd_census(int(argv[2]))
        return 0
    if len(argv) >= 3 and argv[1] == "show":
        # Lean の側に書き写した 3 つの表 (KNOWN) を、破れる等式・満たす等式と並べて出す
        n, N, M = KNOWN[argv[2]]
        assert all(M[a][a] == a for a in range(n))
        assert all(N[N[a]] == a for a in range(n))
        assert all(M[N[M[a][b]]][N[M[N[a]][b]]] == N[b] for a in range(n) for b in range(n))
        show(n, N, M)
        print("  破れる: " + ", ".join(
            "%s%s" % (name, fails(n, N, M, name))
            for name in IDENTITIES if fails(n, N, M, name) is not None))
        print("  満たす: " + ", ".join(
            name for name in IDENTITIES if fails(n, N, M, name) is None))
        return 0
    if len(argv) >= 3 and argv[1] == "relshow":
        # Lean の側に書き写した関係の構造 (REL_KNOWN) を、条件ごとの成否と並べて出す
        rel_report(*REL_KNOWN[argv[2]])
        return 0
    if len(argv) >= 3 and argv[1] == "models":
        cmd_models(int(argv[2]))
        return 0
    if len(argv) >= 4 and argv[1] == "find":
        keep, limit, line2 = [], None, True
        rest = argv[4:]
        while rest:
            if rest[0] == "--keep":
                keep = [k for k in rest[1].split(",") if k]
                rest = rest[2:]
            elif rest[0] == "--limit":
                limit = int(rest[1])
                rest = rest[2:]
            elif rest[0] == "--no-line2":
                line2 = False
                rest = rest[1:]
            else:
                print(__doc__)
                return 2
        return cmd_find(argv[2], int(argv[3]), keep, limit, line2)
    if len(argv) >= 4 and argv[1] == "rel":
        fail = []
        rest = argv[4:]
        while rest:
            if rest[0] == "--fail":
                fail = [k for k in rest[1].split(",") if k]
                rest = rest[2:]
            else:
                print(__doc__)
                return 2
        return cmd_rel(argv[2], int(argv[3]), fail)
    print(__doc__)
    return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv))
