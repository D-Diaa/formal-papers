module

public import PaperLib.Algebra.DivisionRing.BooleanPolarization
public import PaperLib.Algebra.DivisionRing.CentralizerDensity
public import PaperLib.Algebra.DivisionRing.CyclicQuaternion

/-!
# Endomorphism Commutator Walks, Jacobson Density Lifting, and Krylov Matrix-Unit Elimination

This module lifts the symmetric inner-derivation polarization identity from elements of a
characteristic-$2$ division ring $D$ to arbitrary centralizer-linear endomorphisms via Jacobson
density and eliminates distinct-exponent normalized Frobenius sums over finite centers via Krylov
matrix-unit testing, together with centralizer-density witnesses on `CharTwoNoncommDivRing`:
1. **Endomorphism commutator walks and Jacobson density lifting**: sequential endomorphism walks
   `DivisionRing.finWalk`, finite reachable test sets `DivisionRing.krylovReachSet`, multilinear
   expansion over bimultiplication sums (`DivisionRing.finWalk_commutator_bimul_eq_sum`), and
   vanishing of the $S_{d+1} \times S_d$ anticommutator walk sum for arbitrary $E$-linear
   endomorphisms (`DivisionRing.sum_perm_derivation_end_apply_eq_zero`).
2. **Krylov matrix-unit elimination over a finite center**: sparse $E$-linear shift operators along
   a linearly independent Krylov orbit of $R_{\mathrm{op}(t)}$ with base-$B$ exponent spacing
   (`DivisionRing.krylov_commutator_step`, `DivisionRing.krylov_finWalk_eq`), isolation of
   $(\sigma, \tau) = (1, 1)$ (`DivisionRing.krylov_term_eq_ite_eq_one`), and impossibility of
   $\varphi(z^2) = (z^{2^i} + z^{2^k}) \varphi(z)$ ($i < k$) normalized on $E$ over a finite center
   (`DivisionRing.not_apply_sq_eq_pow_add_mul_of_finite_center`).
3. **Characteristic-$2$ centralizer-density witnesses**: non-degeneracy and finite bimultiplication
   approximation of right multiplication by `CharTwoNoncommDivRing.offDiag` over the centralizer
   subfield of `CharTwoNoncommDivRing.diagRoot`.

## Main declarations
- `DivisionRing.finWalk`, `DivisionRing.krylovReachSet`,
  `DivisionRing.sum_perm_derivation_end_apply_eq_zero`: sequential endomorphism walks, finite
  commutator-walk reachable sets, and Jacobson density lifting of polarized inner derivations.
- `DivisionRing.krylov_commutator_step`, `DivisionRing.krylov_term_eq_ite_eq_one`,
  `DivisionRing.not_apply_sq_eq_pow_add_mul_of_finite_center`: Krylov matrix-unit elimination of
  distinct-exponent Frobenius sums over division rings with finite center.
- `DivisionRing.centralizerRightMul_diagRoot_offDiag_ne_zero`,
  `DivisionRing.centralizerRightMul_diagRoot_offDiag_ne_one`,
  `DivisionRing.exists_sum_centralizerLeftMul_mul_centralizerRightMul_diagRoot`: concrete
  centralizer-density witnesses on `CharTwoNoncommDivRing`.
-/

@[expose] public section

section JacobsonDensityAndKrylovElimination

namespace DivisionRing

open PaperLib.Algebra.BooleanPolarization

/-- Sequential application $F_{m-1}(\cdots F_1(F_0(v))\cdots)$ of an $m$-tuple of linear
endomorphisms starting at $v$. -/
def finWalk {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] :
    ∀ {m : ℕ}, (Fin m → Module.End K V) → V → V
  | 0, _, v => v
  | _ + 1, F, v => F (Fin.last _) (finWalk (Fin.init F) v)

/-- Zero-step `DivisionRing.finWalk` acts as the identity on $V$. -/
@[simp, grind =] lemma finWalk_zero {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    (F : Fin 0 → Module.End K V) (v : V) : finWalk F v = v := rfl

/-- Step-$(m + 1)$ `DivisionRing.finWalk` applies $F_m$ after the prefix walk on `Fin.init F`. -/
@[simp, grind =] lemma finWalk_succ {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V]
    {m : ℕ} (F : Fin (m + 1) → Module.End K V) (v : V) :
    finWalk F v = F (Fin.last m) (finWalk (Fin.init F) v) := rfl

/-- Over a semiring $K$, applying an $m$-step walk of finite operator sums
$\sum_{l : \mathrm{Fin}\,(n_s)} G_{s,l}$ to $v \in V$ equals summing the individual walks over
$l \in \prod_{s < m} \mathrm{Fin}\,(n_s)$. -/
lemma finWalk_sum_eq_sum_pi {K V : Type*} [Semiring K] [AddCommMonoid V] [Module K V] {m : ℕ}
    {n : Fin m → ℕ} (G : ∀ s : Fin m, Fin (n s) → Module.End K V) (v : V) :
    finWalk (fun s : Fin m ↦ ∑ l : Fin (n s), G s l) v =
      ∑ l : (∀ s : Fin m, Fin (n s)), finWalk (fun s ↦ G s (l s)) v := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finWalk_succ]
    have hinit : Fin.init (fun s : Fin (m + 1) ↦ ∑ l : Fin (n s), G s l) =
        fun s : Fin m ↦ ∑ l : Fin (n s.castSucc), G s.castSucc l := rfl
    rw [hinit, ih, LinearMap.sum_apply]; simp_rw [map_sum]; rw [← Fintype.sum_prod_type']
    refine Finset.sum_equiv (Fin.snocEquiv fun s : Fin (m + 1) ↦ Fin (n s))
      (fun _ ↦ by simp) fun p _ ↦ ?_
    simp only [finWalk_succ, Fin.snocEquiv_apply]
    have hlast : G (Fin.last m)
        (Fin.snoc (α := fun s : Fin (m + 1) ↦ Fin (n s)) p.2 p.1 (Fin.last m)) =
        G (Fin.last m) p.1 := by simp
    have harg : Fin.init (fun s : Fin (m + 1) ↦
        G s (Fin.snoc (α := fun s : Fin (m + 1) ↦ Fin (n s)) p.2 p.1 s)) =
        fun s : Fin m ↦ G s.castSucc (p.2 s) := by ext s; simp [Fin.init_def]
    rw [hlast, harg]

/-- Applying `DivisionRing.finWalk` to bimultiplications $L_{c_s} R_{\mathrm{op}(w_s)}$ multiplies
$v_0$ on the left by $\prod_s c_s$ and on the right by
`PaperLib.Algebra.BooleanPolarization.finWord` of $w$. -/
lemma finWalk_centralizerLeftMul_mul_rightMul {D : Type*} [DivisionRing D] (t : D)
    [IsMulCommutative (Subfield.setCentralizer ({t} : Set D))] {m : ℕ}
    (c : Fin m → Subfield.setCentralizer ({t} : Set D)) (w : Fin m → D) (v₀ : D) :
    finWalk (fun s : Fin m ↦
      centralizerLeftMul t (c s) * centralizerRightMul t (MulOpposite.op (w s))) v₀ =
    (∏ s : Fin m, c s) • (v₀ * finWord w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [finWalk_succ]
    have hinit : Fin.init (fun s : Fin (m + 1) ↦
        centralizerLeftMul t (c s) * centralizerRightMul t (MulOpposite.op (w s))) =
      fun s : Fin m ↦ centralizerLeftMul t (c s.castSucc) *
        centralizerRightMul t (MulOpposite.op (w s.castSucc)) := rfl
    rw [hinit, ih, mul_apply_eq_comp, centralizerRightMul_apply, MulOpposite.unop_op,
      centralizerLeftMul_apply, Fin.prod_univ_castSucc, mul_comm _ (c (Fin.last m)), finWord_succ]
    simp only [Subfield.smul_def, smul_eq_mul, Subfield.coe_mul, mul_assoc, Fin.init_def]

/-- Set of vectors reachable from $v_0$ in at most $m$ commutator steps with $u$ and $T$. -/
def krylovReachSet {D : Type*} [DivisionRing D] (t : D) {a b : ℕ} (u : Fin a → D)
    (T : Fin b → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D) : ℕ → Set D
  | 0 => {v₀}
  | m + 1 =>
    krylovReachSet t u T v₀ m ∪ ⋃ pq : Fin a × Fin b,
      (fun v ↦ (centralizerRightMul t (MulOpposite.op (u pq.1)) * T pq.2 +
        T pq.2 * centralizerRightMul t (MulOpposite.op (u pq.1))) v) '' krylovReachSet t u T v₀ m

/-- At step $0$, `DivisionRing.krylovReachSet` is the singleton $\{v_0\}$. -/
@[simp, grind =] lemma krylovReachSet_zero {D : Type*} [DivisionRing D] (t : D) {a b : ℕ}
    (u : Fin a → D) (T : Fin b → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D) :
    krylovReachSet t u T v₀ 0 = {v₀} := rfl

/-- Step-$(m + 1)$ unfolding of `DivisionRing.krylovReachSet`. -/
@[simp, grind =] lemma krylovReachSet_succ {D : Type*} [DivisionRing D] (t : D) {a b : ℕ}
    (u : Fin a → D) (T : Fin b → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D)
    (m : ℕ) :
    krylovReachSet t u T v₀ (m + 1) =
      krylovReachSet t u T v₀ m ∪ ⋃ pq : Fin a × Fin b,
        (fun v ↦ (centralizerRightMul t (MulOpposite.op (u pq.1)) * T pq.2 +
          T pq.2 * centralizerRightMul t (MulOpposite.op (u pq.1))) v) ''
            krylovReachSet t u T v₀ m := rfl

/-- `DivisionRing.krylovReachSet` is finite at every step $m \in \mathbb{N}$. -/
lemma finite_krylovReachSet {D : Type*} [DivisionRing D] (t : D) {a b : ℕ} (u : Fin a → D)
    (T : Fin b → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D) (m : ℕ) :
    (krylovReachSet t u T v₀ m).Finite := by
  induction m with
  | zero => exact Set.finite_singleton v₀
  | succ _ ih => exact ih.union (Set.finite_iUnion fun _ ↦ ih.image _)

/-- Every $m$-step commutator walk starting at $v_0$ lands in `DivisionRing.krylovReachSet`. -/
lemma finWalk_mem_krylovReachSet {D : Type*} [DivisionRing D] (t : D) {a b : ℕ}
    (u : Fin a → D) (T : Fin b → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D)
    {m : ℕ} (idx : Fin m → Fin a × Fin b) :
    finWalk (fun s : Fin m ↦
      centralizerRightMul t (MulOpposite.op (u (idx s).1)) * T (idx s).2 +
        T (idx s).2 * centralizerRightMul t (MulOpposite.op (u (idx s).1))) v₀ ∈
      krylovReachSet t u T v₀ m := by
  induction m with
  | zero => exact Set.mem_singleton v₀
  | succ m ih =>
    rw [finWalk_succ, krylovReachSet_succ]
    exact Or.inr (Set.mem_iUnion.mpr ⟨idx (Fin.last m),
      Set.mem_image_of_mem _ (ih (Fin.init idx))⟩)

/-- On a division ring $D$, if $T'$ agrees with $T$ on a set $s$ containing
`DivisionRing.krylovReachSet` at step $m$ and its right translates by every $u_p$, then $T'$ and
$T$ induce the same $m$-step commutator walks from $v_0$. -/
lemma finWalk_eq_of_eq_on_test_set {D : Type*} [DivisionRing D] (t : D) {a b : ℕ}
    (u : Fin a → D) (T T' : Fin b → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D)
    {m : ℕ} {s : Set D} (hsub : krylovReachSet t u T v₀ m ⊆ s)
    (hmul : ∀ v ∈ krylovReachSet t u T v₀ m, ∀ p : Fin a,
      centralizerRightMul t (MulOpposite.op (u p)) v ∈ s)
    (heq : ∀ q : Fin b, ∀ w ∈ s, T' q w = T q w) (idx : Fin m → Fin a × Fin b) :
    finWalk (fun r : Fin m ↦
      centralizerRightMul t (MulOpposite.op (u (idx r).1)) * T' (idx r).2 +
        T' (idx r).2 * centralizerRightMul t (MulOpposite.op (u (idx r).1))) v₀ =
    finWalk (fun r : Fin m ↦
      centralizerRightMul t (MulOpposite.op (u (idx r).1)) * T (idx r).2 +
        T (idx r).2 * centralizerRightMul t (MulOpposite.op (u (idx r).1))) v₀ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hmono : krylovReachSet t u T v₀ m ⊆ krylovReachSet t u T v₀ (m + 1) :=
      Set.subset_union_left
    rw [finWalk_succ, finWalk_succ]
    have hrec := ih (hmono.trans hsub) (fun v hv p ↦ hmul v (hmono hv) p) (Fin.init idx)
    have hv_mem := finWalk_mem_krylovReachSet t u T v₀ (Fin.init idx)
    dsimp only [Fin.init_def] at hrec hv_mem ⊢
    rw [hrec]
    simp only [LinearMap.add_apply, mul_apply_eq_comp]
    rw [heq _ _ (hsub (hmono hv_mem)), heq _ _ (hmul _ (hmono hv_mem) (idx (Fin.last m)).1)]

/-- On a division ring $D$ with commutative centralizer $E = C_D(\{t\})$, applying
$R_{\varphi(u_{\sigma(d)})}$ to a $d$-step commutator walk against bimultiplication sums
$\sum_l L_{c_{q,l}} R_{\mathrm{op}(x_{q,l})}$ expands as an $E$-linear combination of right
multiplications reindexed along $\tau \in S_d$. -/
lemma finWalk_commutator_bimul_eq_sum {D : Type*} [DivisionRing D] (t : D)
    [IsMulCommutative (Subfield.setCentralizer ({t} : Set D))] {d : ℕ} (φ : D →+ D)
    (u : Fin (d + 1) → D) {n : Fin d → ℕ}
    (c : ∀ q : Fin d, Fin (n q) → Subfield.setCentralizer ({t} : Set D))
    (x : ∀ q : Fin d, Fin (n q) → D) (v₀ : D)
    (σ : Equiv.Perm (Fin (d + 1))) (τ : Equiv.Perm (Fin d)) :
    centralizerRightMul t (MulOpposite.op (φ (u (σ (Fin.last d)))))
      (finWalk (fun s : Fin d ↦
        centralizerRightMul t (MulOpposite.op (u (σ s.castSucc))) *
          (∑ l : Fin (n (τ s)), centralizerLeftMul t (c (τ s) l) *
            centralizerRightMul t (MulOpposite.op (x (τ s) l))) +
        (∑ l : Fin (n (τ s)), centralizerLeftMul t (c (τ s) l) *
          centralizerRightMul t (MulOpposite.op (x (τ s) l))) *
          centralizerRightMul t (MulOpposite.op (u (σ s.castSucc)))) v₀) =
    ∑ l' : (∀ q : Fin d, Fin (n q)), (∏ q : Fin d, c q (l' q)) •
      (v₀ * (finWord (fun s : Fin d ↦
        u (σ s.castSucc) * x (τ s) (l' (τ s)) + x (τ s) (l' (τ s)) * u (σ s.castSucc)) *
          φ (u (σ (Fin.last d))))) := by
  have hcomm_bimul : ∀ (w y : D) (e : Subfield.setCentralizer ({t} : Set D)),
      centralizerRightMul t (MulOpposite.op w) *
        (centralizerLeftMul t e * centralizerRightMul t (MulOpposite.op y)) +
      (centralizerLeftMul t e * centralizerRightMul t (MulOpposite.op y)) *
        centralizerRightMul t (MulOpposite.op w) =
      centralizerLeftMul t e * centralizerRightMul t (MulOpposite.op (w * y + y * w)) :=
    fun _ _ _ ↦ by ext z; simp [Subfield.smul_def, mul_add, mul_assoc, add_comm]
  have hsum_step : (fun s : Fin d ↦
      centralizerRightMul t (MulOpposite.op (u (σ s.castSucc))) *
        (∑ l : Fin (n (τ s)), centralizerLeftMul t (c (τ s) l) *
          centralizerRightMul t (MulOpposite.op (x (τ s) l))) +
      (∑ l : Fin (n (τ s)), centralizerLeftMul t (c (τ s) l) *
        centralizerRightMul t (MulOpposite.op (x (τ s) l))) *
        centralizerRightMul t (MulOpposite.op (u (σ s.castSucc)))) =
    fun s : Fin d ↦ ∑ l : Fin (n (τ s)), centralizerLeftMul t (c (τ s) l) *
      centralizerRightMul t (MulOpposite.op
        (u (σ s.castSucc) * x (τ s) l + x (τ s) l * u (σ s.castSucc))) := by
    ext s v; rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]; simp_rw [hcomm_bimul]
  rw [hsum_step, finWalk_sum_eq_sum_pi, map_sum]
  simp_rw [finWalk_centralizerLeftMul_mul_rightMul, map_smul, centralizerRightMul_apply,
    MulOpposite.unop_op, mul_assoc]
  let ev := (Equiv.piCongrLeft' (fun q : Fin d ↦ Fin (n q)) τ.symm).symm
  refine Finset.sum_equiv ev (fun _ ↦ by simp) fun l _ ↦ ?_
  have hl : ∀ s : Fin d, l s = ev l (τ s) := fun s ↦ by
    have h := congrFun ((Equiv.piCongrLeft' (fun q ↦ Fin (n q)) τ.symm).apply_symm_apply l) s
    exact (Equiv.piCongrLeft'_apply _ _ _ _ ▸ h).symm
  have hprod : ∏ s : Fin d, c (τ s) (l s) = ∏ q : Fin d, c q (ev l q) := by
    conv_lhs => arg 2; ext s; rw [hl s]
    exact Equiv.Perm.prod_comp τ Finset.univ (fun q ↦ c q (ev l q)) (by simp)
  have hfw : (fun s : Fin d ↦
      u (σ s.castSucc) * x (τ s) (l s) + x (τ s) (l s) * u (σ s.castSucc)) =
    fun s : Fin d ↦
      u (σ s.castSucc) * x (τ s) (ev l (τ s)) + x (τ s) (ev l (τ s)) * u (σ s.castSucc) := by
    ext s; rw [hl s]
  rw [hprod, hfw]

/-- **Jacobson density lifting of symmetric inner-derivation polarization**: on a characteristic-$2$
division ring $D$ with commutative centralizer $E = C_D(\{t\})$, if $i < k$, $d = 2^{k - 1}$,
$\varphi : D \to+ D$ satisfies $\varphi(z^2) = (z^{2^i} + z^{2^k}) \varphi(z)$, and $u :
\mathrm{Fin}\,(d + 1) \to D$ consists of pairwise commuting elements, then the polarized commutator
sum over $S_{d+1} \times S_d$ vanishes for arbitrary $E$-linear endomorphisms
$T_0, \dots, T_{d-1} \in \mathrm{End}_E(D)$ applied to any $v_0 \in D$. -/
theorem sum_perm_derivation_end_apply_eq_zero {D : Type*} [DivisionRing D] [CharP D 2] (t : D)
    [IsMulCommutative (Subfield.setCentralizer ({t} : Set D))] {i k : ℕ} (hik : i < k)
    {φ : D →+ D} (hsq : ∀ z : D, φ (z ^ 2) = (z ^ 2 ^ i + z ^ 2 ^ k) * φ z)
    {u : Fin (2 ^ (k - 1) + 1) → D} (hu : ∀ p q : Fin (2 ^ (k - 1) + 1), Commute (u p) (u q))
    (T : Fin (2 ^ (k - 1)) → Module.End (Subfield.setCentralizer ({t} : Set D)) D) (v₀ : D) :
    ∑ σ : Equiv.Perm (Fin (2 ^ (k - 1) + 1)), ∑ τ : Equiv.Perm (Fin (2 ^ (k - 1))),
      centralizerRightMul t (MulOpposite.op (φ (u (σ (Fin.last (2 ^ (k - 1)))))))
        (finWalk (fun s : Fin (2 ^ (k - 1)) ↦
          centralizerRightMul t (MulOpposite.op (u (σ s.castSucc))) * T (τ s) +
            T (τ s) * centralizerRightMul t (MulOpposite.op (u (σ s.castSucc)))) v₀) = 0 := by
  let d := 2 ^ (k - 1)
  let S_reach : Set D := krylovReachSet t u T v₀ d
  let s_test : Set D := S_reach ∪ ⋃ p : Fin (d + 1),
    (fun v ↦ centralizerRightMul t (MulOpposite.op (u p)) v) '' S_reach
  have hs_fin : s_test.Finite := (finite_krylovReachSet t u T v₀ d).union
    (Set.finite_iUnion fun _ ↦ (finite_krylovReachSet t u T v₀ d).image _)
  choose n c x happrox using fun q : Fin d ↦
    exists_sum_leftMul_mul_rightMul_eq_on_finset t (T q) hs_fin.toFinset
  let T' : Fin d → Module.End (Subfield.setCentralizer ({t} : Set D)) D := fun q ↦
    ∑ l : Fin (n q), centralizerLeftMul t (c q l) * centralizerRightMul t (MulOpposite.op (x q l))
  have hwalk_eq : ∀ (σ : Equiv.Perm (Fin (d + 1))) (τ : Equiv.Perm (Fin d)),
      finWalk (fun s : Fin d ↦
        centralizerRightMul t (MulOpposite.op (u (σ s.castSucc))) * T (τ s) +
          T (τ s) * centralizerRightMul t (MulOpposite.op (u (σ s.castSucc)))) v₀ =
      finWalk (fun s : Fin d ↦
        centralizerRightMul t (MulOpposite.op (u (σ s.castSucc))) * T' (τ s) +
          T' (τ s) * centralizerRightMul t (MulOpposite.op (u (σ s.castSucc)))) v₀ :=
    fun σ τ ↦ (finWalk_eq_of_eq_on_test_set t u T T' v₀ Set.subset_union_left
      (fun v hv p ↦ Or.inr (Set.mem_iUnion.mpr ⟨p, Set.mem_image_of_mem _ hv⟩))
      (fun q w hw ↦ (happrox q w (hs_fin.mem_toFinset.mpr hw)).symm)
      (fun s ↦ (σ s.castSucc, τ s))).symm
  dsimp only [T', d] at hwalk_eq
  simp_rw [hwalk_eq, finWalk_commutator_bimul_eq_sum t φ u c x v₀]
  conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l' _ ↦ ?_
  simp_rw [← Finset.smul_sum, ← Finset.mul_sum]
  rw [sum_perm_derivation_eq_zero_of_apply_sq hik hsq hu (fun q ↦ x q (l' q)), mul_zero, smul_zero]

/-- On a division ring $D$, for $B \ge 2$, $S = 2 B^d$, and $m < d$, applying $[R_{t^{B^p}}, T_q]$
to the Krylov vector $e_{m S}$ yields $e_{(m + 1) S}$ when $(p, q) = (m, m)$ and $0$ otherwise. -/
lemma krylov_commutator_step {D : Type*} [DivisionRing D] (t : D) {d B N : ℕ}
    (hB : 2 ≤ B) (hN : d * (2 * B ^ d) + B ^ d < N) {e : Fin N → D}
    (he_step : ∀ (j w : ℕ) (hj : j < N) (hjw : j + w < N),
      centralizerRightMul t (MulOpposite.op (t ^ w)) (e ⟨j, hj⟩) = e ⟨j + w, hjw⟩)
    {T : Fin d → Module.End (Subfield.setCentralizer ({t} : Set D)) D}
    (hT : ∀ (q : Fin d) (idx : Fin N),
      T q (e idx) = if (idx : ℕ) = (q : ℕ) * (2 * B ^ d) + B ^ (q : ℕ) then
        e ⟨((q : ℕ) + 1) * (2 * B ^ d), by
          exact (Nat.mul_le_mul_right _ q.2).trans_lt (by omega)⟩ else 0)
    {m : ℕ} (hm : m < d) (p : Fin (d + 1)) (q : Fin d) :
    (centralizerRightMul t (MulOpposite.op (t ^ B ^ (p : ℕ))) * T q +
      T q * centralizerRightMul t (MulOpposite.op (t ^ B ^ (p : ℕ))))
        (e ⟨m * (2 * B ^ d), (Nat.mul_le_mul_right _ hm.le).trans_lt (by omega)⟩) =
      if (p : ℕ) = m ∧ (q : ℕ) = m then
        e ⟨(m + 1) * (2 * B ^ d), (Nat.mul_le_mul_right _ hm).trans_lt (by omega)⟩
      else 0 := by
  let S := 2 * B ^ d
  have hBp_pos : 1 ≤ B ^ (p : ℕ) := Nat.one_le_pow _ _ (by omega)
  have hBq_pos : 1 ≤ B ^ (q : ℕ) := Nat.one_le_pow _ _ (by omega)
  have hBp_le : B ^ (p : ℕ) ≤ B ^ d := Nat.pow_le_pow_right (by omega) (by omega)
  have hBq_lt : B ^ (q : ℕ) < B ^ d := Nat.pow_lt_pow_right (by omega) q.2
  have hmS_ne : m * S ≠ (q : ℕ) * S + B ^ (q : ℕ) := by
    rcases lt_trichotomy m (q : ℕ) with hlt | rfl | hgt
    · have hle := Nat.mul_le_mul_right S hlt; dsimp only [S] at hle ⊢; nlinarith
    · omega
    · have hle := Nat.mul_le_mul_right S hgt; dsimp only [S] at hle ⊢; nlinarith
  have hmBp_lt : m * S + B ^ (p : ℕ) < N := by
    have hle := Nat.mul_le_mul_right S hm.le; dsimp only [S] at hle ⊢; omega
  rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hT, ite_eq_right hmS_ne, map_zero,
    zero_add, he_step (m * S) (B ^ (p : ℕ)) _ hmBp_lt, hT]
  have hiff : m * S + B ^ (p : ℕ) = (q : ℕ) * S + B ^ (q : ℕ) ↔ (p : ℕ) = m ∧ (q : ℕ) = m := by
    refine ⟨fun heq ↦ ?_, fun ⟨hp_eq, hq_eq⟩ ↦ by rw [hp_eq, hq_eq]⟩
    have hqm : (q : ℕ) = m := by
      rcases lt_trichotomy m (q : ℕ) with hlt | h_eq | hgt
      · exfalso; have hle := Nat.mul_le_mul_right S hlt; dsimp only [S] at hle heq; nlinarith
      · exact h_eq.symm
      · exfalso; have hle := Nat.mul_le_mul_right S hgt; dsimp only [S] at hle heq; nlinarith
    rw [hqm] at heq
    exact ⟨Nat.pow_right_injective hB (Nat.add_left_cancel heq), hqm⟩
  by_cases hcond : (p : ℕ) = m ∧ (q : ℕ) = m
  · rw [ite_eq_left (hiff.mpr hcond), ite_eq_left hcond]; congr 1; ext; simp [hcond.2]
  · rw [ite_eq_right (mt hiff.mp hcond), ite_eq_right hcond]

/-- Iterating `DivisionRing.krylov_commutator_step` for $r \le d$ steps yields $e_{r S}$ when the
first $r$ permutation entries fix $0, \dots, r - 1$ and $0$ otherwise. -/
lemma krylov_finWalk_eq {D : Type*} [DivisionRing D] (t : D) {d B N : ℕ}
    (hB : 2 ≤ B) (hN : d * (2 * B ^ d) + B ^ d < N) {e : Fin N → D}
    (he_step : ∀ (j w : ℕ) (hj : j < N) (hjw : j + w < N),
      centralizerRightMul t (MulOpposite.op (t ^ w)) (e ⟨j, hj⟩) = e ⟨j + w, hjw⟩)
    {T : Fin d → Module.End (Subfield.setCentralizer ({t} : Set D)) D}
    (hT : ∀ (q : Fin d) (idx : Fin N),
      T q (e idx) = if (idx : ℕ) = (q : ℕ) * (2 * B ^ d) + B ^ (q : ℕ) then
        e ⟨((q : ℕ) + 1) * (2 * B ^ d), by
          exact (Nat.mul_le_mul_right _ q.2).trans_lt (by omega)⟩ else 0)
    (σ : Equiv.Perm (Fin (d + 1))) (τ : Equiv.Perm (Fin d)) (r : ℕ) (hr : r ≤ d) :
    finWalk (fun s : Fin r ↦
      centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ ⟨s, by omega⟩ : ℕ))) *
        T (τ ⟨s, by omega⟩) +
      T (τ ⟨s, by omega⟩) *
        centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ ⟨s, by omega⟩ : ℕ))))
      (e ⟨0, by omega⟩) =
    if ∀ s : Fin r, (σ ⟨s, by omega⟩ : ℕ) = s ∧ (τ ⟨s, by omega⟩ : ℕ) = s then
      e ⟨r * (2 * B ^ d), (Nat.mul_le_mul_right _ hr).trans_lt (by omega)⟩
    else 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [finWalk_succ]
    dsimp only [Fin.init_def, Fin.val_castSucc]
    rw [ih (by omega)]
    have hsucc_iff := Fin.forall_fin_succ' (P := fun s : Fin (r + 1) ↦
      (σ ⟨s, by omega⟩ : ℕ) = s ∧ (τ ⟨s, by omega⟩ : ℕ) = s)
    simp only [Fin.val_castSucc, Fin.val_last] at hsucc_iff ⊢
    by_cases hprev : ∀ s : Fin r, (σ ⟨s, by omega⟩ : ℕ) = s ∧ (τ ⟨s, by omega⟩ : ℕ) = s
    · rw [ite_eq_left hprev,
        krylov_commutator_step t hB hN he_step hT hr (σ ⟨r, by omega⟩) (τ ⟨r, by omega⟩)]
      by_cases hlast : (σ ⟨r, by omega⟩ : ℕ) = r ∧ (τ ⟨r, by omega⟩ : ℕ) = r
      · rw [ite_eq_left hlast, ite_eq_left (hsucc_iff.mpr ⟨hprev, hlast⟩)]
      · rw [ite_eq_right hlast, ite_eq_right fun hall ↦ hlast (hsucc_iff.mp hall).2]
    · rw [ite_eq_right hprev, map_zero, ite_eq_right fun hall ↦ hprev (hsucc_iff.mp hall).1]

/-- A permutation of $\mathrm{Fin}\,(d + 1)$ that fixes every `Fin.castSucc` image ($s < d$)
must be the identity permutation. -/
lemma perm_eq_one_of_forall_castSucc_eq {d : ℕ} {σ : Equiv.Perm (Fin (d + 1))}
    (h : ∀ s : Fin d, (σ s.castSucc : ℕ) = s) : σ = 1 := by
  apply Equiv.ext; intro x
  refine Fin.lastCases ?_ (fun s ↦ Fin.ext (h s)) x
  simp only [Equiv.Perm.one_apply]; by_contra hne
  have hlt : (σ (Fin.last d) : ℕ) < d := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ _).2)
    fun heq ↦ hne (Fin.ext heq)
  let s : Fin d := ⟨(σ (Fin.last d) : ℕ), hlt⟩
  have hlast := congrArg Fin.val (σ.injective (Fin.ext (h s).symm : σ (Fin.last d) = σ s.castSucc))
  simp only [s, Fin.val_last, Fin.val_castSucc] at hlast; omega

/-- Simultaneous pointwise identity on `Fin` $d$ characterizes $(\sigma, \tau) = (1, 1)$ in
$S_{d+1} \times S_d$. -/
lemma forall_castSucc_and_eq_iff_eq_one {d : ℕ} (σ : Equiv.Perm (Fin (d + 1)))
    (τ : Equiv.Perm (Fin d)) :
    (∀ s : Fin d, (σ s.castSucc : ℕ) = s ∧ (τ s : ℕ) = s) ↔ σ = 1 ∧ τ = 1 := by
  refine ⟨fun h ↦ ⟨perm_eq_one_of_forall_castSucc_eq fun s ↦ (h s).1,
    Equiv.ext fun s ↦ Fin.ext (h s).2⟩, ?_⟩
  rintro ⟨rfl, rfl⟩ s; exact ⟨Fin.val_castSucc s, rfl⟩

/-- Distinct vectors of a linearly independent family over a nontrivial ring cannot sum to $0$. -/
lemma false_of_linearIndependent_add_eq_zero {K V : Type*} [Ring K] [Nontrivial K]
    [AddCommGroup V] [Module K V] {N : ℕ} {e : Fin N → V} (he : LinearIndependent K e)
    {idx₁ idx₂ : Fin N} (hne : idx₂ ≠ idx₁) (hsum : e idx₁ + e idx₂ = 0) : False := by
  have hlin : ∑ j : Fin N,
      (if j = idx₁ then (1 : K) else if j = idx₂ then 1 else 0) • e j = 0 := by
    have hsplit : ∀ j : Fin N,
        (if j = idx₁ then (1 : K) else if j = idx₂ then 1 else 0) • e j =
          (if j = idx₁ then e idx₁ else 0) + (if j = idx₂ then e idx₂ else 0) := fun j ↦ by
      by_cases hj1 : j = idx₁
      · subst hj1; simp [hne.symm]
      · by_cases hj2 : j = idx₂
        · subst hj2; simp [hne]
        · simp [hj1, hj2]
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simpa using hsum
  have hc₂ := Fintype.linearIndependent_iff.mp he _ hlin idx₂
  simp [hne] at hc₂

/-- On a division ring $D$, for $B \ge 2$ and $S = 2 B^d$, the $(\sigma, \tau)$-summand of the
$d$-step Krylov commutator walk equals $R_{\varphi(t^{B^d})}(e_{d S})$ when
$(\sigma, \tau) = (1, 1)$ and $0$ otherwise. -/
lemma krylov_term_eq_ite_eq_one {D : Type*} [DivisionRing D] (t : D) {d B N : ℕ}
    (hB : 2 ≤ B) (hN : d * (2 * B ^ d) + B ^ d < N) (φ : D →+ D) {e : Fin N → D}
    (he_step : ∀ (j w : ℕ) (hj : j < N) (hjw : j + w < N),
      centralizerRightMul t (MulOpposite.op (t ^ w)) (e ⟨j, hj⟩) = e ⟨j + w, hjw⟩)
    {T : Fin d → Module.End (Subfield.setCentralizer ({t} : Set D)) D}
    (hT : ∀ (q : Fin d) (idx : Fin N),
      T q (e idx) = if (idx : ℕ) = (q : ℕ) * (2 * B ^ d) + B ^ (q : ℕ) then
        e ⟨((q : ℕ) + 1) * (2 * B ^ d), by
          exact (Nat.mul_le_mul_right _ q.2).trans_lt (by omega)⟩ else 0)
    (σ : Equiv.Perm (Fin (d + 1))) (τ : Equiv.Perm (Fin d)) :
    centralizerRightMul t (MulOpposite.op (φ (t ^ B ^ (σ (Fin.last d) : ℕ))))
      (finWalk (fun s : Fin d ↦
        centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ s.castSucc : ℕ))) * T (τ s) +
          T (τ s) * centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ s.castSucc : ℕ))))
        (e ⟨0, by omega⟩)) =
    if σ = 1 ∧ τ = 1 then
      centralizerRightMul t (MulOpposite.op (φ (t ^ B ^ (Fin.last d : ℕ))))
        (e ⟨d * (2 * B ^ d), by omega⟩)
    else 0 := by
  have hwalk_arg : (fun s : Fin d ↦
      centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ s.castSucc : ℕ))) * T (τ s) +
        T (τ s) * centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ s.castSucc : ℕ)))) =
    fun s : Fin d ↦
      centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ ⟨s, by omega⟩ : ℕ))) *
        T (τ ⟨s, by omega⟩) +
      T (τ ⟨s, by omega⟩) *
        centralizerRightMul t (MulOpposite.op (t ^ B ^ (σ ⟨s, by omega⟩ : ℕ))) := by
    ext s v; have hs : (⟨(s : ℕ), by omega⟩ : Fin (d + 1)) = s.castSucc := rfl; simp [hs]
  rw [hwalk_arg, krylov_finWalk_eq t hB hN he_step hT σ τ d le_rfl]
  have hiff' : (∀ s : Fin d, (σ ⟨s, by omega⟩ : ℕ) = s ∧ (τ ⟨s, by omega⟩ : ℕ) = s) ↔
      σ = 1 ∧ τ = 1 := forall_castSucc_and_eq_iff_eq_one σ τ
  by_cases h1 : σ = 1 ∧ τ = 1
  · rw [ite_eq_left (hiff'.mpr h1), ite_eq_left h1, h1.1]; rfl
  · rw [ite_eq_right (mt hiff'.mp h1), ite_eq_right h1, map_zero]

/-- **Krylov elimination of normalized Frobenius sums over a finite center**: in characteristic $2$,
if $D$ has finite center, $t \ne 0$ has infinite multiplicative order and commutative centralizer
$E = C_D(\{t\})$, and $i < k$, there is no additive map $\varphi : D \to+ D$ satisfying
$\varphi(z^2) = (z^{2^i} + z^{2^k}) \varphi(z)$ on $D$ and $\varphi(s) = s^{2^i} + s^{2^k}$ on
$E$. -/
theorem not_apply_sq_eq_pow_add_mul_of_finite_center {D : Type*} [DivisionRing D] [CharP D 2]
    [Finite (Subring.center D)] {t : D} (ht0 : t ≠ 0) (ht_ord : ∀ m : ℕ, 1 ≤ m → t ^ m ≠ 1)
    [IsMulCommutative (Subfield.setCentralizer ({t} : Set D))] {i k : ℕ} (hik : i < k)
    {φ : D →+ D} (hsq : ∀ z : D, φ (z ^ 2) = (z ^ 2 ^ i + z ^ 2 ^ k) * φ z)
    (hφE : ∀ s ∈ Subfield.setCentralizer ({t} : Set D), φ s = s ^ 2 ^ i + s ^ 2 ^ k) : False := by
  let E := Subfield.setCentralizer ({t} : Set D)
  let d := 2 ^ (k - 1)
  let B := 2 * 2 ^ k + 4
  let S := 2 * B ^ d
  let N := d * S + 2 ^ k * B ^ d + 1
  have h2k_pos : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
  have hN_bound : d * S + B ^ d < N := by dsimp only [N]; nlinarith [Nat.one_le_pow d B (by omega)]
  obtain ⟨v₀, hv₀_ind⟩ := exists_linearIndependent_pow_apply_of_aeval_ne_zero
    (f := centralizerRightMul t (MulOpposite.op t))
    (fun P hP ↦ aeval_centralizerRightMul_ne_zero ht0 ht_ord hP) N
  let e : Fin N → D := fun j ↦ ((centralizerRightMul t (MulOpposite.op t)) ^ (j : ℕ)) v₀
  have he_step : ∀ (j w : ℕ) (hj : j < N) (hjw : j + w < N),
      centralizerRightMul t (MulOpposite.op (t ^ w)) (e ⟨j, hj⟩) = e ⟨j + w, hjw⟩ :=
    fun j w _ _ ↦ by simp [e, mul_assoc, ← pow_add]
  choose T hT using fun q : Fin d ↦ exists_end_apply_eq_of_linearIndependent hv₀_ind
    (fun idx : Fin N ↦ if (idx : ℕ) = (q : ℕ) * S + B ^ (q : ℕ) then
      e ⟨((q : ℕ) + 1) * S, (Nat.mul_le_mul_right S q.2).trans_lt (by dsimp only [S, N]; omega)⟩
    else 0)
  let u : Fin (d + 1) → D := fun p ↦ t ^ B ^ (p : ℕ)
  have hu_comm : ∀ p q : Fin (d + 1), Commute (u p) (u q) := fun _ _ ↦
    ((Commute.refl t).pow_left _).pow_right _
  have hpol := sum_perm_derivation_end_apply_eq_zero t hik hsq hu_comm T v₀
  have hv₀_eq : v₀ = e ⟨0, by dsimp only [N]; omega⟩ := by simp [e]
  have hu_last : φ (u (Fin.last d)) = t ^ (B ^ d * 2 ^ i) + t ^ (B ^ d * 2 ^ k) := by
    rw [hφE _ (E.pow_mem (Subfield.mem_setCentralizer_singleton_self t) _)]; simp [← pow_mul]
  dsimp only [u, d, S] at hpol hT hN_bound hu_last
  rw [hv₀_eq] at hpol
  simp_rw [krylov_term_eq_ite_eq_one t (by omega) hN_bound φ he_step hT, ite_and] at hpol
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte] at hpol
  have hab_lt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by decide : 1 < 2) hik
  have hBd_pos : 1 ≤ B ^ d := Nat.one_le_pow d B (by omega)
  let idx₁ : Fin N := ⟨2 ^ (k - 1) * (2 * B ^ 2 ^ (k - 1)) + B ^ d * 2 ^ i,
    by dsimp only [N, d, S]; nlinarith⟩
  let idx₂ : Fin N := ⟨2 ^ (k - 1) * (2 * B ^ 2 ^ (k - 1)) + B ^ d * 2 ^ k,
    by dsimp only [N, d, S]; nlinarith⟩
  rw [hu_last, MulOpposite.op_add, map_add, LinearMap.add_apply,
    he_step _ (B ^ d * 2 ^ i) _ idx₁.2, he_step _ (B ^ d * 2 ^ k) _ idx₂.2] at hpol
  exact false_of_linearIndependent_add_eq_zero hv₀_ind
    (fun h ↦ by have hv := congrArg Fin.val h; dsimp only [idx₁, idx₂] at hv; nlinarith) hpol

end DivisionRing

end JacobsonDensityAndKrylovElimination

section CentralizerDensityWitnesses

open scoped CharTwoNoncommDivRing

namespace DivisionRing

/-- On `CharTwoNoncommDivRing`, the centralizer-linear right multiplication operator by
`CharTwoNoncommDivRing.offDiag` over the centralizer subfield of `CharTwoNoncommDivRing.diagRoot`
is nonzero. -/
theorem centralizerRightMul_diagRoot_offDiag_ne_zero :
    centralizerRightMul CharTwoNoncommDivRing.diagRoot
      (MulOpposite.op CharTwoNoncommDivRing.offDiag) ≠ 0 := by
  intro h; exact CharTwoNoncommDivRing.offDiag_ne_zero (by simpa using DFunLike.congr_fun h 1)

/-- On `CharTwoNoncommDivRing`, the centralizer-linear right multiplication operator by
`CharTwoNoncommDivRing.offDiag` over the centralizer subfield of `CharTwoNoncommDivRing.diagRoot`
is distinct from the identity operator. -/
theorem centralizerRightMul_diagRoot_offDiag_ne_one :
    centralizerRightMul CharTwoNoncommDivRing.diagRoot
      (MulOpposite.op CharTwoNoncommDivRing.offDiag) ≠ 1 := by
  intro h; exact CharTwoNoncommDivRing.offDiag_ne_one (by simpa using DFunLike.congr_fun h 1)

/-- On `CharTwoNoncommDivRing`, over the centralizer subfield of `CharTwoNoncommDivRing.diagRoot`,
right multiplication by `CharTwoNoncommDivRing.offDiag` agrees on the two-element subset consisting
of $1$ and `CharTwoNoncommDivRing.offDiag` with a finite sum of products of left centralizer
multiplications and right multiplications. -/
theorem exists_sum_centralizerLeftMul_mul_centralizerRightMul_diagRoot :
    ∃ (m : ℕ)
      (c : Fin m →
        Subfield.setCentralizer ({CharTwoNoncommDivRing.diagRoot} : Set CharTwoNoncommDivRing))
      (d : Fin m → CharTwoNoncommDivRing),
      ∀ v ∈ Finset.cons (1 : CharTwoNoncommDivRing) {CharTwoNoncommDivRing.offDiag}
          (Finset.notMem_singleton.mpr CharTwoNoncommDivRing.offDiag_ne_one.symm),
        centralizerRightMul CharTwoNoncommDivRing.diagRoot
            (MulOpposite.op CharTwoNoncommDivRing.offDiag) v =
          (∑ i : Fin m,
            centralizerLeftMul CharTwoNoncommDivRing.diagRoot (c i) *
              centralizerRightMul CharTwoNoncommDivRing.diagRoot (MulOpposite.op (d i))) v :=
  exists_sum_leftMul_mul_rightMul_eq_on_finset CharTwoNoncommDivRing.diagRoot
    (centralizerRightMul CharTwoNoncommDivRing.diagRoot
      (MulOpposite.op CharTwoNoncommDivRing.offDiag))
    (Finset.cons 1 {CharTwoNoncommDivRing.offDiag}
      (Finset.notMem_singleton.mpr CharTwoNoncommDivRing.offDiag_ne_one.symm))

end DivisionRing

end CentralizerDensityWitnesses
