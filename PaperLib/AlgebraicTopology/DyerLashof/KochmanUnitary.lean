module

public import PaperLib.AlgebraicTopology.HigherKTheoryChromatic.BrownPeterson.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic

/-!
# Kochman's Unitary Dyer–Lashof Operations at All Primes

Develops Kochman's mod-$p$ Dyer–Lashof operations at every prime $p$ (both $p = 2$ and odd primes
$p > 2$) on the canonical algebraic models of $H_*(BU; \mathbb{F}_p) = \mathbb{F}_p[b_1, b_2,
\dots]$, $H_*(U; \mathbb{F}_p) = \Lambda_{\mathbb{F}_p}(\sigma b_0, \sigma b_1, \dots)$, and
$H_*(SU; \mathbb{F}_p) = \Lambda_{\mathbb{F}_p}(\sigma b_1, \sigma b_2, \dots)$, together with
their indecomposable quotient projections, unified indecomposable operations shifting index $n$ by
$(p - 1) j$ with coefficient $\binom{j - 1}{n}$, Cartan-multiplicative lifts via formal power
series, Lucas congruence and exact evaluations, and inductive unit propagation over
$\mathbb{Z}/p\mathbb{Z}$ and $\mathbb{Z}_{(p)}$.

## Main declarations
- `exterior_ιInv_one`, `exterior_ιInv_algebraMap`, `exterior_ιInv_mul`
- `KochmanBU`, `kochmanBU`, `kochmanBUIndec`, `kochmanBUIndec_mul`, `kochmanBUIndec_mul_of_aug`
- `KochmanU`, `kochmanU`, `kochmanUIndec`, `kochmanUIndec_mul`, `kochmanUIndec_mul_of_aug`
- `KochmanSU`, `kochmanSU`, `kochmanSUIndec`, `kochmanSUIndec_mul`, `kochmanSUIndec_mul_of_aug`,
  `kochmanSUToU`, `kochmanSUToU_injective`, `kochmanUIndec_kochmanSUToU`
- `kochmanIndecQ`, `kochmanSUIndecQ`, `kochmanBUIndecQ`, `kochmanIndecQ_lmapDomain_val`,
  `kochmanUTotalQ`, `kochmanUQ`, `kochmanUQ_mul`, `kochmanUIndec_kochmanUQ`, `kochmanSUTotalQ`,
  `kochmanSUQ`, `kochmanSUQ_mul`, `kochmanSUIndec_kochmanSUQ`, `kochmanSUToU_kochmanSUQ`
- `choose_two_mul_sub_one_zmod`, `kochmanIndecQ_self_succ`, `kochmanSUIndecQ_self_succ`,
  `kochmanIndecQ_zero_two`, `kochmanIndecQ_pred_two_mul`, `kochmanSUIndecQ_pred_two_mul`,
  `kochmanUQ_self_succ`, `kochmanUQ_zero_two`, `kochmanUQ_pred_two_mul`,
  `kochmanIndecQ_five_one_two`, `kochmanIndecQ_two_zero_four`,
  `kochmanIndecQ_two_zero_four_ne_five`
- `forall_ne_zero_of_kochman_step`, `isUnit_intLocalAtPrime_iff_toZMod_ne_zero`,
  `forall_isUnit_intLocalAtPrime_of_kochman_step`, `exists_kochman_step_sharpness_witness`
  (in `namespace AlgebraicTopology`).
-/

public section

namespace AlgebraicTopology

/-! ### Canonical Unitary Homology Carriers and Indecomposable Projections -/

section UnitaryCarriers

/-- `ExteriorAlgebra.ιInv` vanishes on `1`. -/
@[simp, grind =] theorem exterior_ιInv_one {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] : ExteriorAlgebra.ιInv (1 : ExteriorAlgebra R M) = 0 := by
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  change (ExteriorAlgebra.toTrivSqZeroExt (1 : ExteriorAlgebra R M)).snd = 0
  rw [map_one]; rfl

/-- `ExteriorAlgebra.ιInv` vanishes on scalars `algebraMap R (ExteriorAlgebra R M) c`. -/
@[simp, grind =] theorem exterior_ιInv_algebraMap {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (c : R) : ExteriorAlgebra.ιInv (algebraMap R (ExteriorAlgebra R M) c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, exterior_ιInv_one, smul_zero]

/-- Derivation law for `ExteriorAlgebra.ιInv` on products in `ExteriorAlgebra R M`. -/
theorem exterior_ιInv_mul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (x y : ExteriorAlgebra R M) :
    ExteriorAlgebra.ιInv (x * y) =
      ExteriorAlgebra.algebraMapInv x • ExteriorAlgebra.ιInv y +
        ExteriorAlgebra.algebraMapInv y • ExteriorAlgebra.ιInv x := by
  let : Module Rᵐᵒᵖ M := Module.compHom _ ((RingHom.id R).fromOpposite mul_comm)
  have : IsCentralScalar R M := ⟨fun _ _ ↦ rfl⟩
  have hfst : ∀ z : ExteriorAlgebra R M,
      (ExteriorAlgebra.toTrivSqZeroExt z).fst = ExteriorAlgebra.algebraMapInv z := by
    have h : (TrivSqZeroExt.fstHom R R M).comp ExteriorAlgebra.toTrivSqZeroExt =
        ExteriorAlgebra.algebraMapInv := by ext m; simp [ExteriorAlgebra.algebraMapInv]
    exact fun z ↦ AlgHom.congr_fun h z
  change (ExteriorAlgebra.toTrivSqZeroExt (x * y)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, hfst x, hfst y, op_smul_eq_smul]; rfl

/-- Canonical polynomial carrier for $H_*(BU; \mathbb{F}_p) = \mathbb{F}_p[b_1, b_2, \dots]$,
where $b_n$ ($n \in \mathbb{N}_+$) has homological weight $2 n$. -/
abbrev KochmanBU (p : ℕ) : Type := MvPolynomial ℕ+ (ZMod p)
/-- Canonical polynomial generator $b_n \in H_{2n}(BU; \mathbb{F}_p)$ for $n \in \mathbb{N}_+$. -/
noncomputable def kochmanBU (p : ℕ) (n : ℕ+) : KochmanBU p := MvPolynomial.X n
lemma kochmanBU_def (p : ℕ) (n : ℕ+) : kochmanBU p n = MvPolynomial.X n := by rw [kochmanBU]
/-- On a nontrivial ring $\mathbb{Z}/p\mathbb{Z}$, each generator $b_n$ is nonzero. -/
theorem kochmanBU_ne_zero (p : ℕ) [Nontrivial (ZMod p)] (n : ℕ+) : kochmanBU p n ≠ 0 := by
  rw [kochmanBU_def]; exact MvPolynomial.X_ne_zero n

/-- Canonical indecomposable quotient projection
$H_*(BU; \mathbb{F}_p) \to (\mathbb{N}_+ \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def kochmanBUIndec (p : ℕ) : KochmanBU p →ₗ[ZMod p] (ℕ+ →₀ ZMod p) :=
  (TrivSqZeroExt.sndHom (ZMod p) (ℕ+ →₀ ZMod p)).comp
    (MvPolynomial.aeval (fun n : ℕ+ ↦
      TrivSqZeroExt.inr (R := ZMod p) (Finsupp.single n (1 : ZMod p)))).toLinearMap
lemma kochmanBUIndec_def (p : ℕ) (x : KochmanBU p) :
    kochmanBUIndec p x =
      (MvPolynomial.aeval (fun n : ℕ+ ↦
        TrivSqZeroExt.inr (R := ZMod p) (Finsupp.single n (1 : ZMod p))) x).snd := by
  rw [kochmanBUIndec]; rfl
@[simp, grind =] theorem kochmanBUIndec_one (p : ℕ) : kochmanBUIndec p 1 = 0 := by
  rw [kochmanBUIndec_def, map_one]; rfl
@[simp, grind =] theorem kochmanBUIndec_C (p : ℕ) (c : ZMod p) :
    kochmanBUIndec p (MvPolynomial.C c) = 0 := by
  rw [MvPolynomial.C_eq_smul_one, map_smul, kochmanBUIndec_one, smul_zero]
@[simp, grind =] theorem kochmanBUIndec_kochmanBU (p : ℕ) (n : ℕ+) :
    kochmanBUIndec p (kochmanBU p n) = Finsupp.single n 1 := by
  rw [kochmanBUIndec_def, kochmanBU_def, MvPolynomial.aeval_X]; rfl

/-- Leibniz formula for the indecomposable projection `kochmanBUIndec` on products. -/
theorem kochmanBUIndec_mul (p : ℕ) (x y : KochmanBU p) :
    kochmanBUIndec p (x * y) =
      MvPolynomial.constantCoeff x • kochmanBUIndec p y +
        MvPolynomial.constantCoeff y • kochmanBUIndec p x := by
  let φ : KochmanBU p →ₐ[ZMod p] TrivSqZeroExt (ZMod p) (ℕ+ →₀ ZMod p) :=
    MvPolynomial.aeval (fun n : ℕ+ ↦
      TrivSqZeroExt.inr (R := ZMod p) (Finsupp.single n (1 : ZMod p)))
  have hfst : ∀ z : KochmanBU p, (φ z).fst = MvPolynomial.constantCoeff z := by
    have h : (TrivSqZeroExt.fstHom (ZMod p) (ZMod p) (ℕ+ →₀ ZMod p)).comp φ =
        MvPolynomial.aeval (0 : ℕ+ → ZMod p) := by ext n; simp [φ]
    exact fun z ↦ by simpa [MvPolynomial.aeval_zero] using AlgHom.congr_fun h z
  rw [kochmanBUIndec_def, kochmanBUIndec_def, kochmanBUIndec_def]
  change (φ (x * y)).snd = _
  rw [map_mul, TrivSqZeroExt.snd_mul, hfst x, hfst y, op_smul_eq_smul]
/-- `kochmanBUIndec` vanishes on decomposable products of augmentation-ideal elements. -/
theorem kochmanBUIndec_mul_of_aug (p : ℕ) {x y : KochmanBU p}
    (hx : MvPolynomial.constantCoeff x = 0) (hy : MvPolynomial.constantCoeff y = 0) :
    kochmanBUIndec p (x * y) = 0 := by
  rw [kochmanBUIndec_mul, hx, hy, zero_smul, zero_smul, add_zero]
@[simp, grind =] theorem kochmanBUIndec_kochmanBU_mul (p : ℕ) (m n : ℕ+) :
    kochmanBUIndec p (kochmanBU p m * kochmanBU p n) = 0 := by
  rw [kochmanBU_def, kochmanBU_def]
  exact kochmanBUIndec_mul_of_aug p (MvPolynomial.constantCoeff_X (R := ZMod p) m)
    (MvPolynomial.constantCoeff_X (R := ZMod p) n)

/-- Canonical exterior-algebra carrier for
$H_*(U; \mathbb{F}_p) = \Lambda_{\mathbb{F}_p}(\sigma b_0, \sigma b_1, \dots)$, where
$\sigma b_n$ ($n \in \mathbb{N}$) has homological degree $2 n + 1$. -/
abbrev KochmanU (p : ℕ) : Type := ExteriorAlgebra (ZMod p) (ℕ →₀ ZMod p)
/-- Canonical exterior generator $\sigma b_n \in H_{2n+1}(U; \mathbb{F}_p)$ ($n \in \mathbb{N}$).
-/
noncomputable def kochmanU (p n : ℕ) : KochmanU p :=
  ExteriorAlgebra.ι (ZMod p) (Finsupp.single n 1)
lemma kochmanU_def (p n : ℕ) :
    kochmanU p n = ExteriorAlgebra.ι (ZMod p) (Finsupp.single n 1) := by rw [kochmanU]
@[simp, grind =] theorem kochmanU_sq (p n : ℕ) : kochmanU p n * kochmanU p n = 0 := by
  rw [kochmanU_def]; exact ExteriorAlgebra.ι_sq_zero _
/-- On a nontrivial ring $\mathbb{Z}/p\mathbb{Z}$, each generator $\sigma b_n$ is nonzero. -/
theorem kochmanU_ne_zero (p : ℕ) [Nontrivial (ZMod p)] (n : ℕ) : kochmanU p n ≠ 0 := by
  rw [kochmanU_def, ne_eq, ExteriorAlgebra.ι_eq_zero_iff]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- Canonical degree-one indecomposable projection
$H_*(U; \mathbb{F}_p) \to (\mathbb{N} \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def kochmanUIndec (p : ℕ) : KochmanU p →ₗ[ZMod p] (ℕ →₀ ZMod p) :=
  ExteriorAlgebra.ιInv
lemma kochmanUIndec_def (p : ℕ) : kochmanUIndec p = ExteriorAlgebra.ιInv := by rw [kochmanUIndec]
@[simp, grind =] theorem kochmanUIndec_one (p : ℕ) : kochmanUIndec p 1 = 0 := by
  rw [kochmanUIndec_def]; exact exterior_ιInv_one
@[simp, grind =] theorem kochmanUIndec_algebraMap (p : ℕ) (c : ZMod p) :
    kochmanUIndec p (algebraMap (ZMod p) (KochmanU p) c) = 0 := by
  rw [kochmanUIndec_def]; exact exterior_ιInv_algebraMap c
@[simp, grind =] theorem kochmanUIndec_kochmanU (p n : ℕ) :
    kochmanUIndec p (kochmanU p n) = Finsupp.single n 1 := by
  rw [kochmanUIndec_def, kochmanU_def]; exact ExteriorAlgebra.ι_leftInverse _
/-- Leibniz formula for the indecomposable projection `kochmanUIndec` on products. -/
theorem kochmanUIndec_mul (p : ℕ) (x y : KochmanU p) :
    kochmanUIndec p (x * y) =
      ExteriorAlgebra.algebraMapInv x • kochmanUIndec p y +
        ExteriorAlgebra.algebraMapInv y • kochmanUIndec p x := by
  rw [kochmanUIndec_def]; exact exterior_ιInv_mul x y
/-- `kochmanUIndec` vanishes on decomposable products of augmentation-ideal elements. -/
theorem kochmanUIndec_mul_of_aug (p : ℕ) {x y : KochmanU p}
    (hx : ExteriorAlgebra.algebraMapInv x = 0) (hy : ExteriorAlgebra.algebraMapInv y = 0) :
    kochmanUIndec p (x * y) = 0 := by
  rw [kochmanUIndec_mul, hx, hy, zero_smul, zero_smul, add_zero]
@[simp, grind =] theorem kochmanUIndec_kochmanU_mul (p m n : ℕ) :
    kochmanUIndec p (kochmanU p m * kochmanU p n) = 0 :=
  kochmanUIndec_mul_of_aug p (by simp [kochmanU_def, ExteriorAlgebra.algebraMapInv])
    (by simp [kochmanU_def, ExteriorAlgebra.algebraMapInv])

/-- Canonical exterior-algebra carrier for
$H_*(SU; \mathbb{F}_p) = \Lambda_{\mathbb{F}_p}(\sigma b_1, \sigma b_2, \dots)$, where
$\sigma b_n$ ($n \in \mathbb{N}_+$) has homological degree $2 n + 1$. -/
abbrev KochmanSU (p : ℕ) : Type := ExteriorAlgebra (ZMod p) (ℕ+ →₀ ZMod p)
/-- Canonical exterior generator $\sigma b_n \in H_{2n+1}(SU; \mathbb{F}_p)$ ($n \in \mathbb{N}_+$).
-/
noncomputable def kochmanSU (p : ℕ) (n : ℕ+) : KochmanSU p :=
  ExteriorAlgebra.ι (ZMod p) (Finsupp.single n 1)
lemma kochmanSU_def (p : ℕ) (n : ℕ+) :
    kochmanSU p n = ExteriorAlgebra.ι (ZMod p) (Finsupp.single n 1) := by rw [kochmanSU]
@[simp, grind =] theorem kochmanSU_sq (p : ℕ) (n : ℕ+) : kochmanSU p n * kochmanSU p n = 0 := by
  rw [kochmanSU_def]; exact ExteriorAlgebra.ι_sq_zero _
/-- On a nontrivial ring $\mathbb{Z}/p\mathbb{Z}$, each generator $\sigma b_n$ is nonzero. -/
theorem kochmanSU_ne_zero (p : ℕ) [Nontrivial (ZMod p)] (n : ℕ+) : kochmanSU p n ≠ 0 := by
  rw [kochmanSU_def, ne_eq, ExteriorAlgebra.ι_eq_zero_iff]
  exact Finsupp.single_ne_zero.mpr one_ne_zero

/-- Canonical degree-one indecomposable projection
$H_*(SU; \mathbb{F}_p) \to (\mathbb{N}_+ \to_0 \mathbb{Z}/p\mathbb{Z})$. -/
noncomputable def kochmanSUIndec (p : ℕ) : KochmanSU p →ₗ[ZMod p] (ℕ+ →₀ ZMod p) :=
  ExteriorAlgebra.ιInv
lemma kochmanSUIndec_def (p : ℕ) : kochmanSUIndec p = ExteriorAlgebra.ιInv := by
  rw [kochmanSUIndec]
@[simp, grind =] theorem kochmanSUIndec_one (p : ℕ) : kochmanSUIndec p 1 = 0 := by
  rw [kochmanSUIndec_def]; exact exterior_ιInv_one
@[simp, grind =] theorem kochmanSUIndec_algebraMap (p : ℕ) (c : ZMod p) :
    kochmanSUIndec p (algebraMap (ZMod p) (KochmanSU p) c) = 0 := by
  rw [kochmanSUIndec_def]; exact exterior_ιInv_algebraMap c
@[simp, grind =] theorem kochmanSUIndec_kochmanSU (p : ℕ) (n : ℕ+) :
    kochmanSUIndec p (kochmanSU p n) = Finsupp.single n 1 := by
  rw [kochmanSUIndec_def, kochmanSU_def]; exact ExteriorAlgebra.ι_leftInverse _
/-- Leibniz formula for the indecomposable projection `kochmanSUIndec` on products. -/
theorem kochmanSUIndec_mul (p : ℕ) (x y : KochmanSU p) :
    kochmanSUIndec p (x * y) =
      ExteriorAlgebra.algebraMapInv x • kochmanSUIndec p y +
        ExteriorAlgebra.algebraMapInv y • kochmanSUIndec p x := by
  rw [kochmanSUIndec_def]; exact exterior_ιInv_mul x y
/-- `kochmanSUIndec` vanishes on decomposable products of augmentation-ideal elements. -/
theorem kochmanSUIndec_mul_of_aug (p : ℕ) {x y : KochmanSU p}
    (hx : ExteriorAlgebra.algebraMapInv x = 0) (hy : ExteriorAlgebra.algebraMapInv y = 0) :
    kochmanSUIndec p (x * y) = 0 := by
  rw [kochmanSUIndec_mul, hx, hy, zero_smul, zero_smul, add_zero]
@[simp, grind =] theorem kochmanSUIndec_kochmanSU_mul (p : ℕ) (m n : ℕ+) :
    kochmanSUIndec p (kochmanSU p m * kochmanSU p n) = 0 :=
  kochmanSUIndec_mul_of_aug p (by simp [kochmanSU_def, ExteriorAlgebra.algebraMapInv])
    (by simp [kochmanSU_def, ExteriorAlgebra.algebraMapInv])

/-- Canonical algebra embedding $H_*(SU; \mathbb{F}_p) \hookrightarrow H_*(U; \mathbb{F}_p)$
induced by $\mathbb{N}_+ \hookrightarrow \mathbb{N}$ on exterior generators. -/
noncomputable def kochmanSUToU (p : ℕ) : KochmanSU p →ₐ[ZMod p] KochmanU p :=
  ExteriorAlgebra.map (Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val)

lemma kochmanSUToU_def (p : ℕ) :
    kochmanSUToU p = ExteriorAlgebra.map (Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val) := by
  rw [kochmanSUToU]
@[simp, grind =] theorem kochmanSUToU_kochmanSU (p : ℕ) (n : ℕ+) :
    kochmanSUToU p (kochmanSU p n) = kochmanU p (n : ℕ) := by
  rw [kochmanSUToU_def, kochmanSU_def, kochmanU_def, ExteriorAlgebra.map_apply_ι,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The canonical embedding `kochmanSUToU p : KochmanSU p →ₐ[ZMod p] KochmanU p` is injective. -/
theorem kochmanSUToU_injective (p : ℕ) : Function.Injective (kochmanSUToU p) := by
  let proj : (ℕ →₀ ZMod p) →ₗ[ZMod p] (ℕ+ →₀ ZMod p) :=
    Finsupp.lsum (ZMod p) fun n ↦ if h : 0 < n then
      LinearMap.toSpanSingleton (ZMod p) (ℕ+ →₀ ZMod p) (Finsupp.single (Nat.toPNat n h) 1) else 0
  have hleft : (ExteriorAlgebra.map proj).comp (kochmanSUToU p) =
      AlgHom.id (ZMod p) (KochmanSU p) := by
    refine ExteriorAlgebra.hom_ext (Finsupp.lhom_ext' fun n ↦ LinearMap.ext_ring ?_)
    change ExteriorAlgebra.map proj (kochmanSUToU p (kochmanSU p n)) = kochmanSU p n
    rw [kochmanSUToU_kochmanSU, kochmanU_def, ExteriorAlgebra.map_apply_ι, kochmanSU_def]
    congr 1
    simp only [proj, Finsupp.lsum_single, n.pos, dite_true, LinearMap.toSpanSingleton_apply,
      one_smul]; rfl
  exact Function.LeftInverse.injective fun x ↦ AlgHom.congr_fun hleft x

/-- `kochmanUIndec` and `kochmanSUIndec` intertwine along `kochmanSUToU`. -/
theorem kochmanUIndec_kochmanSUToU (p : ℕ) (x : KochmanSU p) :
    kochmanUIndec p (kochmanSUToU p x) =
      Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val (kochmanSUIndec p x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, kochmanUIndec_algebraMap, kochmanSUIndec_algebraMap, map_zero]
  | ι v =>
    rw [kochmanSUToU_def, ExteriorAlgebra.map_apply_ι, kochmanUIndec_def, kochmanSUIndec_def,
      ExteriorAlgebra.ι_leftInverse, ExteriorAlgebra.ι_leftInverse]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | mul a b ha hb =>
    have haug : ∀ z : KochmanSU p,
        ExteriorAlgebra.algebraMapInv (kochmanSUToU p z) = ExteriorAlgebra.algebraMapInv z := by
      have h : ExteriorAlgebra.algebraMapInv.comp (kochmanSUToU p) =
          ExteriorAlgebra.algebraMapInv := ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦ by
            simp [kochmanSUToU_def, ExteriorAlgebra.algebraMapInv])
      exact fun z ↦ AlgHom.congr_fun h z
    rw [map_mul, kochmanUIndec_mul, kochmanSUIndec_mul, haug a, haug b, ha, hb, map_add,
      map_smul, map_smul]

end UnitaryCarriers

/-! ### Kochman Dyer–Lashof Operations on Indecomposables and Exterior Algebras -/

section KochmanOperations

/-- Unified mod-$p$ Kochman Dyer–Lashof operation on $(\mathbb{N} \to_0 \mathbb{Z}/p\mathbb{Z})$,
sending $e_n \mapsto \binom{j - 1}{n} e_{n + (p - 1) j}$ for $j \ge 1$ and $0$ for $j = 0$. At
$p = 2$, $(p - 1) j = j$ models $Q^{2j}(\sigma b_n) = \binom{j - 1}{n} \sigma b_{n + j}$; at odd
primes $p > 2$, $(p - 1) j$ models $Q^j(\sigma b_n) = \binom{j - 1}{n} \sigma b_{n + (p - 1) j}$.
-/
noncomputable def kochmanIndecQ (p j : ℕ) : (ℕ →₀ ZMod p) →ₗ[ZMod p] (ℕ →₀ ZMod p) :=
  Finsupp.lsum (ZMod p) fun n : ℕ ↦ LinearMap.toSpanSingleton (ZMod p) (ℕ →₀ ZMod p)
    (if j = 0 then 0 else ((j - 1).choose n : ZMod p) • Finsupp.single (n + (p - 1) * j) 1)

lemma kochmanIndecQ_def (p j : ℕ) :
    kochmanIndecQ p j = Finsupp.lsum (ZMod p) fun n : ℕ ↦
      LinearMap.toSpanSingleton (ZMod p) (ℕ →₀ ZMod p)
        (if j = 0 then 0 else ((j - 1).choose n : ZMod p) • Finsupp.single (n + (p - 1) * j) 1) :=
  by rw [kochmanIndecQ]
@[simp, grind =] theorem kochmanIndecQ_zero (p : ℕ) : kochmanIndecQ p 0 = 0 := by
  ext n; simp [kochmanIndecQ_def]
theorem kochmanIndecQ_single (p j n : ℕ) :
    kochmanIndecQ p j (Finsupp.single n 1) =
      if j = 0 then 0 else ((j - 1).choose n : ZMod p) • Finsupp.single (n + (p - 1) * j) 1 := by
  rw [kochmanIndecQ_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
@[simp, grind =] theorem kochmanIndecQ_single_of_ne_zero (p : ℕ) {j : ℕ} (hj : j ≠ 0) (n : ℕ) :
    kochmanIndecQ p j (Finsupp.single n 1) =
      ((j - 1).choose n : ZMod p) • Finsupp.single (n + (p - 1) * j) 1 := by
  rw [kochmanIndecQ_single, ite_eq_right hj]

/-- Instability vanishing on indecomposables: `kochmanIndecQ p j (single n 1) = 0` when $j \le n$.
-/
theorem kochmanIndecQ_single_eq_zero_of_le (p : ℕ) {j n : ℕ} (h : j ≤ n) :
    kochmanIndecQ p j (Finsupp.single n 1) = 0 := by
  rw [kochmanIndecQ_single]; split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by omega : j - 1 < n), Nat.cast_zero, zero_smul]

/-- Restricted mod-$p$ Kochman Dyer–Lashof operation on the positive-index indecomposables
$(\mathbb{N}_+ \to_0 \mathbb{Z}/p\mathbb{Z})$ of $H_*(SU; \mathbb{F}_p)$. -/
noncomputable def kochmanSUIndecQ (p j : ℕ) : (ℕ+ →₀ ZMod p) →ₗ[ZMod p] (ℕ+ →₀ ZMod p) :=
  Finsupp.lsum (ZMod p) fun n : ℕ+ ↦ LinearMap.toSpanSingleton (ZMod p) (ℕ+ →₀ ZMod p)
    (if j = 0 then 0 else ((j - 1).choose (n : ℕ) : ZMod p) •
      Finsupp.single (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) 1)

lemma kochmanSUIndecQ_def (p j : ℕ) :
    kochmanSUIndecQ p j = Finsupp.lsum (ZMod p) fun n : ℕ+ ↦
      LinearMap.toSpanSingleton (ZMod p) (ℕ+ →₀ ZMod p)
        (if j = 0 then 0 else ((j - 1).choose (n : ℕ) : ZMod p) •
          Finsupp.single (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) 1) := by
  rw [kochmanSUIndecQ]
@[simp, grind =] theorem kochmanSUIndecQ_zero (p : ℕ) : kochmanSUIndecQ p 0 = 0 := by
  ext n; simp [kochmanSUIndecQ_def]
theorem kochmanSUIndecQ_single (p j : ℕ) (n : ℕ+) :
    kochmanSUIndecQ p j (Finsupp.single n 1) =
      if j = 0 then 0 else ((j - 1).choose (n : ℕ) : ZMod p) •
        Finsupp.single (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) 1 := by
  rw [kochmanSUIndecQ_def, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, one_smul]
@[simp, grind =] theorem kochmanSUIndecQ_single_of_ne_zero (p : ℕ) {j : ℕ} (hj : j ≠ 0) (n : ℕ+) :
    kochmanSUIndecQ p j (Finsupp.single n 1) =
      ((j - 1).choose (n : ℕ) : ZMod p) •
        Finsupp.single (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) 1 := by
  rw [kochmanSUIndecQ_single, ite_eq_right hj]

/-- Mod-$p$ Kochman Dyer–Lashof operation on the indecomposable quotient
$Q H_*(BU; \mathbb{F}_p) \cong (\mathbb{N}_+ \to_0 \mathbb{Z}/p\mathbb{Z})$, matching
`kochmanSUIndecQ` under homology suspension. -/
noncomputable def kochmanBUIndecQ (p j : ℕ) : (ℕ+ →₀ ZMod p) →ₗ[ZMod p] (ℕ+ →₀ ZMod p) :=
  kochmanSUIndecQ p j

/-- Homology suspension identifies the indecomposable Kochman operations on $BU$ and $SU$. -/
theorem kochmanBUIndecQ_eq_kochmanSUIndecQ (p j : ℕ) :
    kochmanBUIndecQ p j = kochmanSUIndecQ p j := by rw [kochmanBUIndecQ]
@[simp, grind =] theorem kochmanBUIndecQ_zero (p : ℕ) : kochmanBUIndecQ p 0 = 0 := by
  rw [kochmanBUIndecQ_eq_kochmanSUIndecQ, kochmanSUIndecQ_zero]
theorem kochmanBUIndecQ_single (p j : ℕ) (n : ℕ+) :
    kochmanBUIndecQ p j (Finsupp.single n 1) =
      if j = 0 then 0 else ((j - 1).choose (n : ℕ) : ZMod p) •
        Finsupp.single (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) 1 := by
  rw [kochmanBUIndecQ_eq_kochmanSUIndecQ, kochmanSUIndecQ_single]
@[simp, grind =] theorem kochmanBUIndecQ_single_of_ne_zero (p : ℕ) {j : ℕ} (hj : j ≠ 0) (n : ℕ+) :
    kochmanBUIndecQ p j (Finsupp.single n 1) =
      ((j - 1).choose (n : ℕ) : ZMod p) •
        Finsupp.single (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) 1 := by
  rw [kochmanBUIndecQ_single, ite_eq_right hj]

/-- Compatibility of `kochmanIndecQ` with `kochmanSUIndecQ` along $\mathbb{N}_+ \hookrightarrow
\mathbb{N}$. -/
theorem kochmanIndecQ_lmapDomain_val (p j : ℕ) (v : ℕ+ →₀ ZMod p) :
    kochmanIndecQ p j (Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val v) =
      Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val (kochmanSUIndecQ p j v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | single n c =>
    have hsmul : Finsupp.single n c = c • Finsupp.single n (1 : ZMod p) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, map_smul, map_smul, map_smul]; congr 1
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, kochmanIndecQ_single,
      kochmanSUIndecQ_single]
    split_ifs
    · rw [map_zero]
    · rw [map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]; rfl

/-- Compatibility of `kochmanIndecQ` with `kochmanBUIndecQ` along $\mathbb{N}_+ \hookrightarrow
\mathbb{N}$. -/
theorem kochmanIndecQ_lmapDomain_val_BU (p j : ℕ) (v : ℕ+ →₀ ZMod p) :
    kochmanIndecQ p j (Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val v) =
      Finsupp.lmapDomain (ZMod p) (ZMod p) PNat.val (kochmanBUIndecQ p j v) := by
  rw [kochmanBUIndecQ_eq_kochmanSUIndecQ]; exact kochmanIndecQ_lmapDomain_val p j v

/-! #### Exterior-Algebra Cartan Lift via Formal Power Series -/

private lemma exterior_sum_antidiagonal_ι_mul_ι {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (w : ℕ → M) (k : ℕ) :
    ∑ a ∈ Finset.antidiagonal k,
      ExteriorAlgebra.ι R (w a.1) * ExteriorAlgebra.ι R (w a.2) = 0 := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
    ExteriorAlgebra.ι R (w i) * ExteriorAlgebra.ι R (w j))]
  let S := Finset.range (k + 1)
  let Slt := S.filter (fun a ↦ 2 * a < k)
  let Sge := S.filter (fun a ↦ ¬ 2 * a < k)
  have h1 := (Finset.sum_filter_add_sum_filter_not S (fun a ↦ 2 * a < k)
    (fun a ↦ ExteriorAlgebra.ι R (w a) * ExteriorAlgebra.ι R (w (k - a)))).symm
  have h2 := (Finset.sum_filter_add_sum_filter_not Sge (fun a ↦ 2 * a = k)
    (fun a ↦ ExteriorAlgebra.ι R (w a) * ExteriorAlgebra.ι R (w (k - a)))).symm
  have heq : ∑ a ∈ Sge.filter (fun a ↦ 2 * a = k),
      ExteriorAlgebra.ι R (w a) * ExteriorAlgebra.ι R (w (k - a)) = 0 :=
    Finset.sum_eq_zero fun a ha ↦ by
      have h2a : 2 * a = k := (Finset.mem_filter.mp ha).2
      rw [show k - a = a by omega, ExteriorAlgebra.ι_sq_zero]
  have hbij : ∑ a ∈ Sge.filter (fun a ↦ ¬ 2 * a = k),
        ExteriorAlgebra.ι R (w a) * ExteriorAlgebra.ι R (w (k - a)) =
      ∑ a ∈ Slt, ExteriorAlgebra.ι R (w (k - a)) * ExteriorAlgebra.ι R (w a) := by
    refine Finset.sum_nbij' (fun a ↦ k - a) (fun a ↦ k - a) ?_ ?_ ?_ ?_ ?_
    · intro a ha; simp only [Sge, Slt, S, Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a ha; simp only [Sge, Slt, S, Finset.mem_filter, Finset.mem_range] at ha ⊢; omega
    · intro a ha; simp only [Sge, S, Finset.mem_filter, Finset.mem_range] at ha; omega
    · intro a ha; simp only [Slt, S, Finset.mem_filter, Finset.mem_range] at ha; omega
    · intro a ha; simp only [Sge, S, Finset.mem_filter, Finset.mem_range] at ha
      rw [show k - (k - a) = a by omega]
  rw [h1, h2, heq, zero_add, hbij, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun a _ ↦ ExteriorAlgebra.ι_add_mul_swap (w a) (w (k - a))

private noncomputable def exteriorLiftTotalQ {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : ℕ → M →ₗ[R] M) :
    ExteriorAlgebra R M →ₐ[R] PowerSeries (ExteriorAlgebra R M) :=
  ExteriorAlgebra.lift R
    ⟨{ toFun := fun v ↦ PowerSeries.mk fun j ↦
          if j = 0 then ExteriorAlgebra.ι R v else ExteriorAlgebra.ι R (q j v)
       map_add' := fun u v ↦ by
         ext j; rw [PowerSeries.coeff_mk, LinearMap.map_add (PowerSeries.coeff j),
           PowerSeries.coeff_mk, PowerSeries.coeff_mk]; split_ifs <;> simp
       map_smul' := fun r v ↦ by
         ext j; rw [RingHom.id_apply, PowerSeries.coeff_mk, PowerSeries.coeff_smul,
           PowerSeries.coeff_mk]; split_ifs <;> simp },
     fun v ↦ by
       let w : ℕ → M := fun j ↦ if j = 0 then v else q j v
       let f : PowerSeries (ExteriorAlgebra R M) := PowerSeries.mk fun j ↦
         if j = 0 then ExteriorAlgebra.ι R v else ExteriorAlgebra.ι R (q j v)
       have hmk : f = PowerSeries.mk fun j ↦ ExteriorAlgebra.ι R (w j) := by
         ext j; simp only [f, PowerSeries.coeff_mk, w]; split_ifs <;> rfl
       change f * f = 0
       rw [hmk]; ext k; rw [PowerSeries.coeff_mul, map_zero]; simp_rw [PowerSeries.coeff_mk]
       exact exterior_sum_antidiagonal_ι_mul_ι w k⟩

private lemma exteriorLiftTotalQ_coeff_ι {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : ℕ → M →ₗ[R] M) (v : M) (j : ℕ) :
    PowerSeries.coeff j (exteriorLiftTotalQ q (ExteriorAlgebra.ι R v)) =
      if j = 0 then ExteriorAlgebra.ι R v else ExteriorAlgebra.ι R (q j v) := by
  rw [exteriorLiftTotalQ, ExteriorAlgebra.lift_ι_apply]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk]

private lemma exteriorLiftTotalQ_coeff_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : ℕ → M →ₗ[R] M) (x : ExteriorAlgebra R M) :
    PowerSeries.coeff 0 (exteriorLiftTotalQ q x) = x := by
  let ψ : ExteriorAlgebra R M →ₐ[R] ExteriorAlgebra R M :=
    { toRingHom := PowerSeries.constantCoeff.comp (exteriorLiftTotalQ q).toRingHom
      commutes' := fun r ↦ by
        simp only [RingHom.toFun_eq_coe, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, PowerSeries.algebraMap_apply,
          PowerSeries.constantCoeff_C] }
  have hψ : ψ = AlgHom.id R (ExteriorAlgebra R M) := ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦
    by change PowerSeries.constantCoeff (exteriorLiftTotalQ q (ExteriorAlgebra.ι R v)) = _
       rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, exteriorLiftTotalQ_coeff_ι,
         ite_eq_left rfl]; rfl)
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply]; exact AlgHom.congr_fun hψ x

private lemma exteriorLiftTotalQ_algebraMapInv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : ℕ → M →ₗ[R] M) (j : ℕ) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.algebraMapInv (PowerSeries.coeff j (exteriorLiftTotalQ q x)) =
      if j = 0 then ExteriorAlgebra.algebraMapInv x else 0 := by
  let lhs : ExteriorAlgebra R M →ₐ[R] PowerSeries R :=
    { toRingHom := (PowerSeries.map ExteriorAlgebra.algebraMapInv.toRingHom).comp
        (exteriorLiftTotalQ q).toRingHom
      commutes' := fun r ↦ by
        ext k; simp only [RingHom.toFun_eq_coe, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, PowerSeries.algebraMap_apply,
          PowerSeries.coeff_map, PowerSeries.coeff_C]
        split_ifs; · exact ExteriorAlgebra.algebraMap_leftInverse M r
        · exact map_zero _ }
  let rhs : ExteriorAlgebra R M →ₐ[R] PowerSeries R :=
    { toRingHom := PowerSeries.C.comp ExteriorAlgebra.algebraMapInv.toRingHom
      commutes' := fun r ↦ by
        simp only [RingHom.toFun_eq_coe, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ExteriorAlgebra.algebraMap_leftInverse M r,
          PowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] }
  have heq : lhs = rhs := ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦ by
    ext k; change ExteriorAlgebra.algebraMapInv
        (PowerSeries.coeff k (exteriorLiftTotalQ q (ExteriorAlgebra.ι R v))) =
      PowerSeries.coeff k (PowerSeries.C (ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R v)))
    have hι : ∀ w : M, ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι R w) = 0 := fun w ↦ by
      simp [ExteriorAlgebra.algebraMapInv]
    rw [exteriorLiftTotalQ_coeff_ι, hι v, map_zero, map_zero]; split_ifs <;> rw [hι])
  have hk := congr_arg (PowerSeries.coeff j) (AlgHom.congr_fun heq x)
  change ExteriorAlgebra.algebraMapInv (PowerSeries.coeff j (exteriorLiftTotalQ q x)) =
    PowerSeries.coeff j (PowerSeries.C (ExteriorAlgebra.algebraMapInv x)) at hk
  rw [hk, PowerSeries.coeff_C]

private lemma exteriorLiftTotalQ_ιInv {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (q : ℕ → M →ₗ[R] M) {j : ℕ} (hj : j ≠ 0) (x : ExteriorAlgebra R M) :
    ExteriorAlgebra.ιInv (PowerSeries.coeff j (exteriorLiftTotalQ q x)) =
      q j (ExteriorAlgebra.ιInv x) := by
  induction x using ExteriorAlgebra.induction with
  | algebraMap c =>
    rw [AlgHom.commutes, PowerSeries.algebraMap_apply, PowerSeries.coeff_C, ite_eq_right hj,
      map_zero, exterior_ιInv_algebraMap, map_zero]
  | ι v =>
    rw [exteriorLiftTotalQ_coeff_ι, ite_eq_right hj, ExteriorAlgebra.ι_leftInverse,
      ExteriorAlgebra.ι_leftInverse]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, map_add, ha, hb]
  | mul a b ha hb =>
    rw [map_mul, PowerSeries.coeff_mul, map_sum,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun u v ↦ ExteriorAlgebra.ιInv
        (PowerSeries.coeff u (exteriorLiftTotalQ q a) *
          PowerSeries.coeff v (exteriorLiftTotalQ q b)))]
    simp_rw [exterior_ιInv_mul, exteriorLiftTotalQ_algebraMapInv]; rw [Finset.sum_add_distrib]
    have hsum1 : ∑ k ∈ Finset.range (j + 1),
        (if k = 0 then ExteriorAlgebra.algebraMapInv a else 0) •
          ExteriorAlgebra.ιInv (PowerSeries.coeff (j - k) (exteriorLiftTotalQ q b)) =
        ExteriorAlgebra.algebraMapInv a •
          ExteriorAlgebra.ιInv (PowerSeries.coeff j (exteriorLiftTotalQ q b)) :=
      Finset.sum_eq_single 0 (fun k _ hk ↦ by rw [ite_eq_right hk, zero_smul])
        (fun h0 ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos j)) h0) |>.trans (by simp)
    have hsum2 : ∑ k ∈ Finset.range (j + 1),
        (if j - k = 0 then ExteriorAlgebra.algebraMapInv b else 0) •
          ExteriorAlgebra.ιInv (PowerSeries.coeff k (exteriorLiftTotalQ q a)) =
        ExteriorAlgebra.algebraMapInv b •
          ExteriorAlgebra.ιInv (PowerSeries.coeff j (exteriorLiftTotalQ q a)) :=
      Finset.sum_eq_single j
        (fun k hk hkj ↦ by
          have : k < j := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkj
          rw [ite_eq_right (by omega : j - k ≠ 0), zero_smul])
        (fun hj' ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj') |>.trans (by simp)
    rw [hsum1, hsum2, ha, hb, map_add, map_smul, map_smul]

/-- Total Cartan-multiplicative Kochman Dyer–Lashof homomorphism
$Q_{\mathrm{tot}} \colon H_*(U; \mathbb{F}_p) \to H_*(U; \mathbb{F}_p)[\![t]\!]$. -/
noncomputable def kochmanUTotalQ (p : ℕ) : KochmanU p →ₐ[ZMod p] PowerSeries (KochmanU p) :=
  exteriorLiftTotalQ (kochmanIndecQ p)

/-- Algebra-level mod-$p$ Kochman Dyer–Lashof operation
$Q^j \colon H_*(U; \mathbb{F}_p) \to H_*(U; \mathbb{F}_p)$. -/
noncomputable def kochmanUQ (p j : ℕ) : KochmanU p →ₗ[ZMod p] KochmanU p :=
  ((PowerSeries.coeff j).restrictScalars (ZMod p)).comp (kochmanUTotalQ p).toLinearMap
lemma kochmanUQ_def (p j : ℕ) (x : KochmanU p) :
    kochmanUQ p j x = PowerSeries.coeff j (kochmanUTotalQ p x) := by rw [kochmanUQ]; rfl
@[simp, grind =] theorem kochmanUQ_zero (p : ℕ) (x : KochmanU p) : kochmanUQ p 0 x = x := by
  rw [kochmanUQ_def, kochmanUTotalQ]; exact exteriorLiftTotalQ_coeff_zero (kochmanIndecQ p) x
@[simp, grind =] theorem kochmanUQ_one (p j : ℕ) : kochmanUQ p j 1 = if j = 0 then 1 else 0 := by
  rw [kochmanUQ_def, map_one, PowerSeries.coeff_one]
theorem kochmanUQ_kochmanU (p j n : ℕ) :
    kochmanUQ p j (kochmanU p n) = if j = 0 then kochmanU p n
      else ((j - 1).choose n : ZMod p) • kochmanU p (n + (p - 1) * j) := by
  rw [kochmanUQ_def, kochmanUTotalQ, kochmanU_def, exteriorLiftTotalQ_coeff_ι]
  split_ifs with hj
  · rfl
  · rw [kochmanIndecQ_single_of_ne_zero p hj, map_smul, ← kochmanU_def]
@[simp, grind =] theorem kochmanUQ_kochmanU_of_ne_zero (p : ℕ) {j : ℕ} (hj : j ≠ 0) (n : ℕ) :
    kochmanUQ p j (kochmanU p n) =
      ((j - 1).choose n : ZMod p) • kochmanU p (n + (p - 1) * j) := by
  rw [kochmanUQ_kochmanU, ite_eq_right hj]
/-- Full Cartan formula for `kochmanUQ` on arbitrary products in `KochmanU p`. -/
theorem kochmanUQ_mul (p j : ℕ) (x y : KochmanU p) :
    kochmanUQ p j (x * y) =
      ∑ a ∈ Finset.antidiagonal j, kochmanUQ p a.1 x * kochmanUQ p a.2 y := by
  rw [kochmanUQ_def, map_mul, PowerSeries.coeff_mul]; rfl
/-- Range-indexed form of the Cartan formula for `kochmanUQ`. -/
theorem kochmanUQ_mul_range (p j : ℕ) (x y : KochmanU p) :
    kochmanUQ p j (x * y) =
      ∑ a ∈ Finset.range (j + 1), kochmanUQ p a x * kochmanUQ p (j - a) y := by
  rw [kochmanUQ_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ kochmanUQ p a x * kochmanUQ p b y)]
/-- Augmentation compatibility of `kochmanUQ`: $\varepsilon(Q^j(x)) = \delta_{j, 0} \varepsilon(x)$.
-/
theorem algebraMapInv_kochmanUQ (p j : ℕ) (x : KochmanU p) :
    ExteriorAlgebra.algebraMapInv (kochmanUQ p j x) =
      if j = 0 then ExteriorAlgebra.algebraMapInv x else 0 := by
  rw [kochmanUQ_def, kochmanUTotalQ]; exact exteriorLiftTotalQ_algebraMapInv (kochmanIndecQ p) j x
/-- Indecomposable intertwining theorem on `KochmanU p` for all $j \ge 1$. -/
theorem kochmanUIndec_kochmanUQ (p : ℕ) {j : ℕ} (hj : j ≠ 0) (x : KochmanU p) :
    kochmanUIndec p (kochmanUQ p j x) = kochmanIndecQ p j (kochmanUIndec p x) := by
  rw [kochmanUIndec_def, kochmanUQ_def, kochmanUTotalQ]
  exact exteriorLiftTotalQ_ιInv (kochmanIndecQ p) hj x
/-- Total Cartan-multiplicative Kochman Dyer–Lashof homomorphism
$Q_{\mathrm{tot}} \colon H_*(SU; \mathbb{F}_p) \to H_*(SU; \mathbb{F}_p)[\![t]\!]$. -/
noncomputable def kochmanSUTotalQ (p : ℕ) : KochmanSU p →ₐ[ZMod p] PowerSeries (KochmanSU p) :=
  exteriorLiftTotalQ (kochmanSUIndecQ p)
/-- Algebra-level mod-$p$ Kochman Dyer–Lashof operation
$Q^j \colon H_*(SU; \mathbb{F}_p) \to H_*(SU; \mathbb{F}_p)$. -/
noncomputable def kochmanSUQ (p j : ℕ) : KochmanSU p →ₗ[ZMod p] KochmanSU p :=
  ((PowerSeries.coeff j).restrictScalars (ZMod p)).comp (kochmanSUTotalQ p).toLinearMap
lemma kochmanSUQ_def (p j : ℕ) (x : KochmanSU p) :
    kochmanSUQ p j x = PowerSeries.coeff j (kochmanSUTotalQ p x) := by rw [kochmanSUQ]; rfl
@[simp, grind =] theorem kochmanSUQ_zero (p : ℕ) (x : KochmanSU p) : kochmanSUQ p 0 x = x := by
  rw [kochmanSUQ_def, kochmanSUTotalQ]; exact exteriorLiftTotalQ_coeff_zero (kochmanSUIndecQ p) x
@[simp, grind =] theorem kochmanSUQ_one (p j : ℕ) : kochmanSUQ p j 1 = if j = 0 then 1 else 0 := by
  rw [kochmanSUQ_def, map_one, PowerSeries.coeff_one]
theorem kochmanSUQ_kochmanSU (p j : ℕ) (n : ℕ+) :
    kochmanSUQ p j (kochmanSU p n) =
      if j = 0 then kochmanSU p n else ((j - 1).choose (n : ℕ) : ZMod p) •
        kochmanSU p (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) := by
  rw [kochmanSUQ_def, kochmanSUTotalQ, kochmanSU_def, exteriorLiftTotalQ_coeff_ι]
  split_ifs with hj
  · rfl
  · rw [kochmanSUIndecQ_single_of_ne_zero p hj, map_smul, ← kochmanSU_def]
@[simp, grind =] theorem kochmanSUQ_kochmanSU_of_ne_zero (p : ℕ) {j : ℕ} (hj : j ≠ 0) (n : ℕ+) :
    kochmanSUQ p j (kochmanSU p n) = ((j - 1).choose (n : ℕ) : ZMod p) •
      kochmanSU p (Nat.toPNat ((n : ℕ) + (p - 1) * j) (Nat.add_pos_left n.pos _)) := by
  rw [kochmanSUQ_kochmanSU, ite_eq_right hj]
/-- Full Cartan formula for `kochmanSUQ` on arbitrary products in `KochmanSU p`. -/
theorem kochmanSUQ_mul (p j : ℕ) (x y : KochmanSU p) :
    kochmanSUQ p j (x * y) =
      ∑ a ∈ Finset.antidiagonal j, kochmanSUQ p a.1 x * kochmanSUQ p a.2 y := by
  rw [kochmanSUQ_def, map_mul, PowerSeries.coeff_mul]; rfl
/-- Indecomposable intertwining theorem on `KochmanSU p` for all $j \ge 1$. -/
theorem kochmanSUIndec_kochmanSUQ (p : ℕ) {j : ℕ} (hj : j ≠ 0) (x : KochmanSU p) :
    kochmanSUIndec p (kochmanSUQ p j x) = kochmanSUIndecQ p j (kochmanSUIndec p x) := by
  rw [kochmanSUIndec_def, kochmanSUQ_def, kochmanSUTotalQ]
  exact exteriorLiftTotalQ_ιInv (kochmanSUIndecQ p) hj x
/-- The canonical inclusion `kochmanSUToU p` intertwines `kochmanSUQ` and `kochmanUQ`. -/
theorem kochmanSUToU_kochmanSUQ (p j : ℕ) (x : KochmanSU p) :
    kochmanSUToU p (kochmanSUQ p j x) = kochmanUQ p j (kochmanSUToU p x) := by
  let lhs : KochmanSU p →ₐ[ZMod p] PowerSeries (KochmanU p) :=
    { toRingHom := (PowerSeries.map (kochmanSUToU p).toRingHom).comp (kochmanSUTotalQ p).toRingHom
      commutes' := fun c ↦ by
        ext k; simp only [RingHom.toFun_eq_coe, RingHom.coe_comp, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes, PowerSeries.algebraMap_apply,
          PowerSeries.coeff_map, PowerSeries.coeff_C]
        split_ifs; · exact AlgHom.commutes (kochmanSUToU p) c
        · exact map_zero _ }
  let rhs : KochmanSU p →ₐ[ZMod p] PowerSeries (KochmanU p) :=
    (kochmanUTotalQ p).comp (kochmanSUToU p)
  have heq : lhs = rhs := ExteriorAlgebra.hom_ext (LinearMap.ext fun v ↦ by
    ext k
    change kochmanSUToU p (PowerSeries.coeff k (kochmanSUTotalQ p (ExteriorAlgebra.ι (ZMod p) v))) =
      PowerSeries.coeff k (kochmanUTotalQ p (kochmanSUToU p (ExteriorAlgebra.ι (ZMod p) v)))
    rw [kochmanSUToU_def, ExteriorAlgebra.map_apply_ι, kochmanSUTotalQ, kochmanUTotalQ,
      exteriorLiftTotalQ_coeff_ι, exteriorLiftTotalQ_coeff_ι]
    split_ifs
    · rw [ExteriorAlgebra.map_apply_ι]
    · rw [ExteriorAlgebra.map_apply_ι, kochmanIndecQ_lmapDomain_val])
  exact congr_arg (PowerSeries.coeff j) (AlgHom.congr_fun heq x)

end KochmanOperations

/-! ### Lucas Congruence, Exact Evaluations, and Low-Degree Witnesses -/

section Evaluations

private lemma kochman_self_succ_index {p n : ℕ} (hp : 1 ≤ p) :
    n + (p - 1) * (n + 1) = p * n + p - 1 := by
  have h : n + (p - 1) * (n + 1) + 1 = p * n + p := by
    calc n + (p - 1) * (n + 1) + 1 = (p - 1 + 1) * (n + 1) := by ring
      _ = p * (n + 1) := by rw [Nat.sub_add_cancel hp]
      _ = p * n + p := by ring
  omega

private lemma kochman_pred_two_mul_index {p : ℕ} (hp : 2 ≤ p) :
    p - 1 + (p - 1) * (2 * p) = 2 * p ^ 2 - p - 1 := by
  have h : p - 1 + (p - 1) * (2 * p) + (p + 1) = 2 * p ^ 2 := by
    zify [show 1 ≤ p by omega]; ring
  omega

/-- **Lucas binomial congruence at $2 p - 1$**: for every prime $p$,
$\binom{2 p - 1}{p - 1} \equiv 1 \pmod p$. -/
theorem choose_two_mul_sub_one_zmod (p : ℕ) [Fact p.Prime] :
    ((2 * p - 1).choose (p - 1) : ZMod p) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hmod := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (n := 2 * p - 1) (k := p - 1) (p := p)
  rw [(ZMod.natCast_eq_natCast_iff _ _ p).mpr hmod]
  have hd : 2 * p - 1 = (p - 1) + p * 1 := by omega
  have h1 : (2 * p - 1) % p = p - 1 := by
    rw [hd, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (2 * p - 1) / p = 1 := by
    rw [hd, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  rw [h1, Nat.mod_eq_of_lt (by omega : p - 1 < p), h3, Nat.div_eq_of_lt (by omega : p - 1 < p),
    Nat.choose_self, Nat.choose_zero_right, mul_one, Nat.cast_one]

/-- Self-successor Kochman evaluation at all positive moduli $p$. -/
theorem kochmanIndecQ_self_succ (p : ℕ) [NeZero p] (n : ℕ) :
    kochmanIndecQ p (n + 1) (Finsupp.single n 1) = Finsupp.single (p * n + p - 1) 1 := by
  rw [kochmanIndecQ_single_of_ne_zero p (Nat.succ_ne_zero n), Nat.succ_sub_one, Nat.choose_self,
    Nat.cast_one, one_smul, kochman_self_succ_index NeZero.one_le]
/-- Self-successor Kochman evaluation on `kochmanSUIndecQ` for all $n \in \mathbb{N}_+$. -/
theorem kochmanSUIndecQ_self_succ (p : ℕ) [NeZero p] (n : ℕ+) :
    kochmanSUIndecQ p ((n : ℕ) + 1) (Finsupp.single n 1) =
      Finsupp.single (Nat.toPNat (p * (n : ℕ) + p - 1)
        (Nat.sub_pos_of_lt (by have := NeZero.one_le (n := p); have := n.pos; nlinarith))) 1 := by
  rw [kochmanSUIndecQ_single_of_ne_zero p (Nat.succ_ne_zero _), Nat.succ_sub_one,
    Nat.choose_self, Nat.cast_one, one_smul]
  congr 1; exact PNat.eq (kochman_self_succ_index NeZero.one_le)
/-- Degree-$0$ index-$2$ Kochman evaluation for every $p \in \mathbb{N}$. -/
theorem kochmanIndecQ_zero_two (p : ℕ) :
    kochmanIndecQ p 2 (Finsupp.single 0 1) = Finsupp.single (2 * p - 2) 1 := by
  rw [kochmanIndecQ_single_of_ne_zero p (by decide : (2 : ℕ) ≠ 0)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, zero_add]; congr 1; omega
/-- Predecessor-prime Kochman evaluation for every prime $p$. -/
theorem kochmanIndecQ_pred_two_mul (p : ℕ) [Fact p.Prime] :
    kochmanIndecQ p (2 * p) (Finsupp.single (p - 1) 1) =
      Finsupp.single (2 * p ^ 2 - p - 1) 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [kochmanIndecQ_single_of_ne_zero p (by omega : 2 * p ≠ 0),
    choose_two_mul_sub_one_zmod p, one_smul, kochman_pred_two_mul_index hp]
/-- Predecessor-prime Kochman evaluation on `kochmanSUIndecQ` for every prime $p$. -/
theorem kochmanSUIndecQ_pred_two_mul (p : ℕ) [Fact p.Prime] :
    kochmanSUIndecQ p (2 * p)
        (Finsupp.single (Nat.toPNat (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)) 1) =
      Finsupp.single (Nat.toPNat (2 * p ^ 2 - p - 1) (by
        have hp : 2 ≤ p := (Fact.out : p.Prime).two_le; have : p + 2 ≤ 2 * p ^ 2 := by nlinarith
        omega)) 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [kochmanSUIndecQ_single_of_ne_zero p (by omega : 2 * p ≠ 0)]
  change ((2 * p - 1).choose (p - 1) : ZMod p) • _ = _
  rw [choose_two_mul_sub_one_zmod p, one_smul]
  congr 1; exact PNat.eq (kochman_pred_two_mul_index hp)
/-- Algebra-level self-successor evaluation in `KochmanU p`. -/
theorem kochmanUQ_self_succ (p : ℕ) [NeZero p] (n : ℕ) :
    kochmanUQ p (n + 1) (kochmanU p n) = kochmanU p (p * n + p - 1) := by
  rw [kochmanUQ_kochmanU_of_ne_zero p (Nat.succ_ne_zero n), Nat.succ_sub_one, Nat.choose_self,
    Nat.cast_one, one_smul, kochman_self_succ_index NeZero.one_le]
/-- Algebra-level degree-$0$ index-$2$ evaluation in `KochmanU p`. -/
theorem kochmanUQ_zero_two (p : ℕ) :
    kochmanUQ p 2 (kochmanU p 0) = kochmanU p (2 * p - 2) := by
  rw [kochmanUQ_kochmanU_of_ne_zero p (by decide : (2 : ℕ) ≠ 0)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, zero_add]; congr 1; omega
/-- Algebra-level predecessor-prime evaluation in `KochmanU p` for every prime $p$. -/
theorem kochmanUQ_pred_two_mul (p : ℕ) [Fact p.Prime] :
    kochmanUQ p (2 * p) (kochmanU p (p - 1)) = kochmanU p (2 * p ^ 2 - p - 1) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [kochmanUQ_kochmanU_of_ne_zero p (by omega : 2 * p ≠ 0),
    choose_two_mul_sub_one_zmod p, one_smul, kochman_pred_two_mul_index hp]
/-- Concrete prime-$5$ evaluation: $Q^2(\sigma b_1) = \sigma b_9$ on mod-$5$ indecomposables. -/
theorem kochmanIndecQ_five_one_two :
    kochmanIndecQ 5 2 (Finsupp.single 1 1) = Finsupp.single 9 1 := by
  rw [kochmanIndecQ_single_of_ne_zero 5 (by decide : (2 : ℕ) ≠ 0)]; norm_num
/-- Concrete prime-$2$ evaluation: $Q^8(\sigma b_0) = \sigma b_4$ on mod-$2$ indecomposables. -/
theorem kochmanIndecQ_two_zero_four :
    kochmanIndecQ 2 4 (Finsupp.single 0 1) = Finsupp.single 4 1 := by
  rw [kochmanIndecQ_single_of_ne_zero 2 (by decide : (4 : ℕ) ≠ 0)]; norm_num
/-- Exact non-equality witness at $p = 2$: $Q^8(\sigma b_0) = \sigma b_4 \neq \sigma b_5$. -/
theorem kochmanIndecQ_two_zero_four_ne_five :
    kochmanIndecQ 2 4 (Finsupp.single 0 1) ≠ Finsupp.single 5 1 := by
  rw [kochmanIndecQ_two_zero_four]
  intro h; have h4 := congr_arg (fun f : ℕ →₀ ZMod 2 ↦ f 4) h; simp at h4

end Evaluations

/-! ### Inductive Mod-$p$ and $p$-Local Unit Propagation -/

section UnitPropagation

/-- **Inductive mod-$p$ unit-propagation theorem**: for any prime $p$ and any sequence
$c \colon \mathbb{N}_+ \to \mathbb{Z}/p\mathbb{Z}$, if $c(p - 1) \neq 0$, $c(i) \neq 0$ whenever
$p \nmid (i + 1)$, and $c(n) \neq 0 \implies c(p n + p - 1) \neq 0$ for all $n \in \mathbb{N}_+$,
then $c(i) \neq 0$ for every $i \in \mathbb{N}_+$. -/
theorem forall_ne_zero_of_kochman_step (p : ℕ) [Fact p.Prime] (c : ℕ+ → ZMod p)
    (hpred : c (Nat.toPNat (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt)) ≠ 0)
    (hndvd : ∀ i : ℕ+, ¬ p ∣ ((i : ℕ) + 1) → c i ≠ 0)
    (hstep : ∀ n : ℕ+, c n ≠ 0 →
      c (Nat.toPNat (p * (n : ℕ) + p - 1)
        (Nat.sub_pos_of_lt (by have := (Fact.out : p.Prime).two_le; have := n.pos; nlinarith))) ≠ 0)
    : ∀ i : ℕ+, c i ≠ 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hnat : ∀ m : ℕ, ∀ (hm : 0 < m), c (Nat.toPNat m hm) ≠ 0 := fun m ↦ by
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      by_cases hdvd : p ∣ (m + 1)
      · obtain ⟨k, hk⟩ := hdvd
        have hkpos : 1 ≤ k := by nlinarith
        rcases eq_or_lt_of_le hkpos with rfl | hk2
        · have heq : Nat.toPNat m hm =
              Nat.toPNat (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt) :=
            PNat.eq (by change m = p - 1; omega)
          rw [heq]; exact hpred
        · have hn_pos : 0 < k - 1 := by omega
          have h2k : 2 * k ≤ p * k := Nat.mul_le_mul_right k hp
          let n : ℕ+ := Nat.toPNat (k - 1) hn_pos
          have hcn : c n ≠ 0 := ih (k - 1) (by omega) hn_pos
          have hm_eq : m = p * (n : ℕ) + p - 1 := by
            change m = p * (k - 1) + p - 1
            have hpk : p * (k - 1) + p = p * k := by
              calc p * (k - 1) + p = p * (k - 1 + 1) := by ring
                _ = p * k := by rw [Nat.sub_add_cancel (by omega)]
            omega
          rw [PNat.eq hm_eq (m := Nat.toPNat m hm) (n := Nat.toPNat (p * (n : ℕ) + p - 1)
            (Nat.sub_pos_of_lt (by have := n.pos; nlinarith)))]
          exact hstep n hcn
      · exact hndvd (Nat.toPNat m hm) hdvd
  exact fun i ↦ hnat i.1 i.pos

/-- An element $x \in \mathbb{Z}_{(p)}$ is a unit if and only if its mod-$p$ residue
`BrownPeterson.intLocalAtPrimeToZMod p x` is nonzero. -/
theorem isUnit_intLocalAtPrime_iff_toZMod_ne_zero (p : ℕ) [Fact p.Prime]
    (x : BrownPeterson.IntLocalAtPrime p) :
    IsUnit x ↔ BrownPeterson.intLocalAtPrimeToZMod p x ≠ 0 := by
  have hmax : IsLocalRing.maximalIdeal (BrownPeterson.IntLocalAtPrime p) =
      Ideal.span {(p : BrownPeterson.IntLocalAtPrime p)} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal (I := Ideal.span {(p : ℤ)}), Ideal.map_span]
    simp
  rw [← IsLocalRing.notMem_maximalIdeal, hmax, ← Ideal.Quotient.eq_zero_iff_mem, ne_eq,
    ← BrownPeterson.intLocalAtPrimeQuotientSpanEquivZMod_mk p x,
    (BrownPeterson.intLocalAtPrimeQuotientSpanEquivZMod p).map_eq_zero_iff]

/-- **Inductive $\mathbb{Z}_{(p)}$-unit-propagation theorem**: for any prime $p$ and any sequence
$u \colon \mathbb{N}_+ \to \mathbb{Z}_{(p)}$, if $u(p - 1)$ is a unit, $u(i)$ is a unit whenever
$p \nmid (i + 1)$, and $u(n)$ a unit implies $u(p n + p - 1)$ a unit for all $n \in \mathbb{N}_+$,
then $u(i)$ is a unit in $\mathbb{Z}_{(p)}$ for every $i \in \mathbb{N}_+$. -/
theorem forall_isUnit_intLocalAtPrime_of_kochman_step (p : ℕ) [Fact p.Prime]
    (u : ℕ+ → BrownPeterson.IntLocalAtPrime p)
    (hpred : IsUnit (u (Nat.toPNat (p - 1) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt))))
    (hndvd : ∀ i : ℕ+, ¬ p ∣ ((i : ℕ) + 1) → IsUnit (u i))
    (hstep : ∀ n : ℕ+, IsUnit (u n) →
      IsUnit (u (Nat.toPNat (p * (n : ℕ) + p - 1)
        (Nat.sub_pos_of_lt (by have := (Fact.out : p.Prime).two_le; have := n.pos; nlinarith))))) :
    ∀ i : ℕ+, IsUnit (u i) := by
  simp_rw [isUnit_intLocalAtPrime_iff_toZMod_ne_zero p] at hpred hndvd hstep ⊢
  exact forall_ne_zero_of_kochman_step p (fun i ↦ BrownPeterson.intLocalAtPrimeToZMod p (u i))
    hpred hndvd hstep

/-- **Sharpness witness for `forall_ne_zero_of_kochman_step`**: for every prime $p$, dropping the
base hypothesis $c(p - 1) \neq 0$ allows a nontrivial sequence $c \colon \mathbb{N}_+ \to
\mathbb{Z}/p\mathbb{Z}$ satisfying both the non-divisible and Kochman-step hypotheses while
vanishing at $p^k - 1$ for every $k \ge 1$ and remaining nonzero at $p$. -/
theorem exists_kochman_step_sharpness_witness (p : ℕ) [Fact p.Prime] :
    ∃ c : ℕ+ → ZMod p,
      (∀ i : ℕ+, ¬ p ∣ ((i : ℕ) + 1) → c i ≠ 0) ∧
      (∀ n : ℕ+, c n ≠ 0 →
        c (Nat.toPNat (p * (n : ℕ) + p - 1)
          (Nat.sub_pos_of_lt (by
            have := (Fact.out : p.Prime).two_le; have := n.pos; nlinarith))) ≠ 0) ∧
      c (Nat.toPNat p (Fact.out : p.Prime).pos) ≠ 0 ∧
      (∀ k : ℕ, (hk : 1 ≤ k) →
        c (Nat.toPNat (p ^ k - 1) (Nat.sub_pos_of_lt (lt_of_lt_of_le (Fact.out : p.Prime).one_lt
          (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk)))) = 0) := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let isPow : ℕ+ → Prop := fun i ↦ ∃ k : ℕ, 1 ≤ k ∧ (i : ℕ) + 1 = p ^ k
  refine ⟨fun i ↦ if isPow i then 0 else 1, ?_, ?_, ?_, ?_⟩
  · intro i hndvd; dsimp only
    have hnot : ¬ isPow i := by rintro ⟨k, hk, hEq⟩; exact hndvd (hEq ▸ dvd_pow_self p (by omega))
    rw [ite_eq_right hnot]; exact one_ne_zero
  · intro n hcn; dsimp only at hcn ⊢
    have hnotn : ¬ isPow n := fun h ↦ hcn (ite_eq_left h)
    have hnotm : ¬ isPow (Nat.toPNat (p * (n : ℕ) + p - 1)
        (Nat.sub_pos_of_lt (by have := n.pos; nlinarith))) := by
      rintro ⟨k, hk, hEq⟩; change (p * (n : ℕ) + p - 1) + 1 = p ^ k at hEq
      have hstep_val : p * (n : ℕ) + p - 1 + 1 = p * ((n : ℕ) + 1) := by
        rw [Nat.sub_add_cancel (by have := Nat.mul_pos (by omega : 0 < p) n.pos; omega)]; ring
      rw [hstep_val] at hEq
      have hmul' : p * ((n : ℕ) + 1) = p * p ^ (k - 1) := by
        rw [hEq, ← pow_succ', Nat.sub_add_cancel hk]
      have hdiv : (n : ℕ) + 1 = p ^ (k - 1) := Nat.eq_of_mul_eq_mul_left (by omega) hmul'
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp at hdiv
      · exact hnotn ⟨k - 1, by omega, hdiv⟩
    rw [ite_eq_right hnotm]; exact one_ne_zero
  · dsimp only
    have hnotp : ¬ isPow (Nat.toPNat p (Fact.out : p.Prime).pos) := by
      rintro ⟨k, hk, hEq⟩; change p + 1 = p ^ k at hEq
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp at hEq
      · have hsq : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right (by omega) hk2
        have hgt : p + 1 < p ^ 2 := by nlinarith
        omega
    rw [ite_eq_right hnotp]; exact one_ne_zero
  · intro k hk; dsimp only
    have hpow : isPow (Nat.toPNat (p ^ k - 1) (Nat.sub_pos_of_lt
        (lt_of_lt_of_le (Fact.out : p.Prime).one_lt
          (by simpa using Nat.pow_le_pow_right (Fact.out : p.Prime).pos hk)))) :=
      ⟨k, hk, by change (p ^ k - 1) + 1 = p ^ k; have := Nat.one_le_pow k p (by omega); omega⟩
    rw [ite_eq_left hpow]

end UnitPropagation

end AlgebraicTopology
