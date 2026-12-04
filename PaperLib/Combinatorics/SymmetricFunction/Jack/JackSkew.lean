module

public import PaperLib.Combinatorics.SymmetricFunction.Jack.JackInner

/-!
# Skew Jack Symmetric Functions, Alphabet Splitting, and the Skew Cauchy Identity

For $\theta > 0$, this module develops the skew Jack symmetric functions
$Q_{\lambda/\mu}(\cdot; \theta)$ and $P_{\lambda/\mu}(\cdot; \theta)$ via inner-product
adjointness, proves their $\omega_\theta$ duality, establishes Hopf adjointness of the bialphabet
coproduct `addXY` under the tensor-square Jack inner product `jackInner₂ θ`, proves alphabet
splitting for both $Q_\lambda$ and $Q_{\lambda/\mu}$, and proves the graded and
specialized skew Cauchy identities.

## Main declarations

- `TauCeti.SymmetricFunction.skewJackQ`, `TauCeti.SymmetricFunction.skewJackP`,
  `TauCeti.SymmetricFunction.jackInner_skewJackQ`, `TauCeti.SymmetricFunction.jackInner_skewJackP`:
  skew Jack symmetric functions defined by inner-product adjointness.
- `TauCeti.SymmetricFunction.omegaTheta_skewJackQ`,
  `TauCeti.SymmetricFunction.omegaTheta_skewJackP`: $\omega_\theta$ conjugation duality for skew
  Jack symmetric functions.
- `TauCeti.jackInner₂`, `TauCeti.jackInner₂_addXY`: tensor-square Jack inner product on `BiSym ℝ`
  and Hopf adjointness of `SymmetricFunction.addXY ℝ`.
- `TauCeti.addXY_stableJackQ`, `TauCeti.specUnion_stableJackQ`, `TauCeti.addXY_skewJackQ`,
  `TauCeti.specUnion_skewJackQ`: alphabet splitting.
- `TauCeti.sum_skewJackP_tmul_skewJackQ`, `TauCeti.sum_spec_skewJackP_mul_skewJackQ`:
  graded and specialized skew Cauchy identities.
-/

public section

namespace TauCeti

open DirectSum Finset MvPolynomial
open PaperLib (stableJackInner_comm stableJackInner_stablePsumPart)
open scoped TensorProduct

/-! ### 1. Skew Jack Symmetric Functions and Inner-Product Adjointness -/

section SkewJack

/-- **Skew Jack symmetric function ($Q$-normalization)** $Q_{\lambda/\mu}(\cdot; \theta)$:
for $\lambda \vdash n$ and $\mu \vdash m$, the unique homogeneous symmetric function of degree
$n - m$ (or $0$ if $m > n$) satisfying
$\langle Q_{\lambda/\mu}, P_\nu \rangle_\theta = \langle Q_\lambda, P_\mu P_\nu \rangle_\theta$
for all $\nu$. -/
noncomputable def SymmetricFunction.skewJackQ {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) : SymmetricFunction ℝ :=
  if m ≤ n then
    ∑ ν : (n - m).Partition,
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
        (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν) •
        SymmetricFunction.stableJackQ hθ ν
  else 0

/-- Definitional equation for `SymmetricFunction.skewJackQ`. -/
theorem SymmetricFunction.skewJackQ_def {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.skewJackQ hθ lam mu =
      if m ≤ n then
        ∑ ν : (n - m).Partition,
          PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
            (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν) •
            SymmetricFunction.stableJackQ hθ ν
      else 0 := by
  rfl

/-- **Skew Jack symmetric function ($P$-normalization)** $P_{\lambda/\mu}(\cdot; \theta)$:
for $\lambda \vdash n$ and $\mu \vdash m$, the unique homogeneous symmetric function of degree
$n - m$ (or $0$ if $m > n$) satisfying
$\langle P_{\lambda/\mu}, Q_\nu \rangle_\theta = \langle P_\lambda, Q_\mu Q_\nu \rangle_\theta$
for all $\nu$. -/
noncomputable def SymmetricFunction.skewJackP {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) : SymmetricFunction ℝ :=
  if m ≤ n then
    ∑ ν : (n - m).Partition,
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)
        (SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ ν) •
        SymmetricFunction.stableJackP hθ ν
  else 0

/-- Definitional equation for `SymmetricFunction.skewJackP`. -/
theorem SymmetricFunction.skewJackP_def {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.skewJackP hθ lam mu =
      if m ≤ n then
        ∑ ν : (n - m).Partition,
          PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)
            (SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ ν) •
            SymmetricFunction.stableJackP hθ ν
      else 0 := by
  rfl

/-- `skewJackQ` vanishes when $|\lambda| < |\mu|$. -/
theorem SymmetricFunction.skewJackQ_eq_zero_of_lt {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (h : n < m) (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.skewJackQ hθ lam mu = 0 := by
  rw [SymmetricFunction.skewJackQ_def, ite_eq_right (not_le.mpr h)]

/-- `skewJackP` vanishes when $|\lambda| < |\mu|$. -/
theorem SymmetricFunction.skewJackP_eq_zero_of_lt {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (h : n < m) (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.skewJackP hθ lam mu = 0 := by
  rw [SymmetricFunction.skewJackP_def, ite_eq_right (not_le.mpr h)]

private lemma linear_eq_of_stableJackP {θ : ℝ} (hθ : 0 < θ)
    (L₁ L₂ : SymmetricFunction ℝ →ₗ[ℝ] ℝ)
    (h : ∀ (k : ℕ) (ν : k.Partition),
      L₁ (SymmetricFunction.stableJackP hθ ν) = L₂ (SymmetricFunction.stableJackP hθ ν))
    (f : SymmetricFunction ℝ) : L₁ f = L₂ f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of k g =>
    have hdecomp : (DirectSum.of _ k g : SymmetricFunction ℝ) =
        ∑ ν : k.Partition,
          (stableJackPBasis hθ k).repr g ν • SymmetricFunction.stableJackP hθ ν := by
      conv_lhs => rw [← (stableJackPBasis hθ k).sum_repr g, ← DirectSum.lof_eq_of (R := ℝ)]
      simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackPBasis_apply,
        SymmetricFunction.stableJackP_def]
    rw [hdecomp, map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, map_smul, h k ν]

private lemma linear_eq_of_stableJackQ {θ : ℝ} (hθ : 0 < θ)
    (L₁ L₂ : SymmetricFunction ℝ →ₗ[ℝ] ℝ)
    (h : ∀ (k : ℕ) (ν : k.Partition),
      L₁ (SymmetricFunction.stableJackQ hθ ν) = L₂ (SymmetricFunction.stableJackQ hθ ν))
    (f : SymmetricFunction ℝ) : L₁ f = L₂ f := by
  induction f using DirectSum.induction_on with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of k g =>
    have hdecomp : (DirectSum.of _ k g : SymmetricFunction ℝ) =
        ∑ ν : k.Partition,
          (stableJackQBasis hθ k).repr g ν • SymmetricFunction.stableJackQ hθ ν := by
      conv_lhs => rw [← (stableJackQBasis hθ k).sum_repr g, ← DirectSum.lof_eq_of (R := ℝ)]
      simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackQBasis_apply,
        SymmetricFunction.stableJackQ_def]
    rw [hdecomp, map_sum, map_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_smul, map_smul, h k ν]

/-- **Adjointness characterization of `skewJackQ`**: for any $f \in \Lambda_{\mathbb{R}}$,
$$\langle Q_{\lambda/\mu}, f \rangle_\theta = \langle Q_\lambda, P_\mu f \rangle_\theta.$$ -/
theorem SymmetricFunction.jackInner_skewJackQ {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) (f : SymmetricFunction ℝ) :
    PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.skewJackQ hθ lam mu) f =
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
        (SymmetricFunction.stableJackP hθ mu * f) := by
  refine linear_eq_of_stableJackP hθ
    (PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.skewJackQ hθ lam mu))
    ((PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)).comp
      (LinearMap.mulLeft ℝ (SymmetricFunction.stableJackP hθ mu))) (fun k ν ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [SymmetricFunction.skewJackQ_def]
  have hmul_deg : SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν =
      DirectSum.of _ (m + k) (GradedMonoid.GMul.mul (TauCeti.stableJackP hθ mu)
        (TauCeti.stableJackP hθ ν)) := by
    rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def, DirectSum.of_mul_of]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, map_sum, LinearMap.sum_apply]
    by_cases hk : k = n - m
    · subst hk
      rw [Finset.sum_eq_single ν]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
          PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ ν),
          SymmetricFunction.jackInner_stableJackP_stableJackQ, ite_eq_left rfl, mul_one]
      · intro ρ _ hρ
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
          PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ ρ),
          SymmetricFunction.jackInner_stableJackP_stableJackQ,
          ite_eq_right (fun h ↦ hρ (by cases h; rfl)), mul_zero]
      · intro h; exact absurd (mem_univ ν) h
    · have hne : n ≠ m + k := by omega
      rw [hmul_deg, SymmetricFunction.stableJackQ_def,
        PaperLib.SymmetricFunction.jackInner_of_ne θ hne]
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← SymmetricFunction.stableJackQ_def,
        PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ ρ),
        SymmetricFunction.jackInner_stableJackP_stableJackQ,
        ite_eq_right (fun h ↦ hk (congrArg Sigma.fst h)), mul_zero]
  · rw [ite_eq_right hmn, map_zero, LinearMap.zero_apply, hmul_deg,
      SymmetricFunction.stableJackQ_def, PaperLib.SymmetricFunction.jackInner_of_ne θ (by omega)]

/-- **Adjointness characterization of `skewJackP`**: for any $f \in \Lambda_{\mathbb{R}}$,
$$\langle P_{\lambda/\mu}, f \rangle_\theta = \langle P_\lambda, Q_\mu f \rangle_\theta.$$ -/
theorem SymmetricFunction.jackInner_skewJackP {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) (f : SymmetricFunction ℝ) :
    PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.skewJackP hθ lam mu) f =
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)
        (SymmetricFunction.stableJackQ hθ mu * f) := by
  refine linear_eq_of_stableJackQ hθ
    (PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.skewJackP hθ lam mu))
    ((PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)).comp
      (LinearMap.mulLeft ℝ (SymmetricFunction.stableJackQ hθ mu))) (fun k ν ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  rw [SymmetricFunction.skewJackP_def]
  have hmul_deg : SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ ν =
      DirectSum.of _ (m + k) (GradedMonoid.GMul.mul (TauCeti.stableJackQ hθ mu)
        (TauCeti.stableJackQ hθ ν)) := by
    rw [SymmetricFunction.stableJackQ_def, SymmetricFunction.stableJackQ_def, DirectSum.of_mul_of]
  by_cases hmn : m ≤ n
  · rw [ite_eq_left hmn, map_sum, LinearMap.sum_apply]
    by_cases hk : k = n - m
    · subst hk
      rw [Finset.sum_eq_single ν]
      · rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
          SymmetricFunction.jackInner_stableJackP_stableJackQ, ite_eq_left rfl, mul_one]
      · intro ρ _ hρ
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul,
          SymmetricFunction.jackInner_stableJackP_stableJackQ,
          ite_eq_right (fun h ↦ hρ (by cases h; rfl)), mul_zero]
      · intro h; exact absurd (mem_univ ν) h
    · have hne : n ≠ m + k := by omega
      rw [hmul_deg, SymmetricFunction.stableJackP_def,
        PaperLib.SymmetricFunction.jackInner_of_ne θ hne]
      refine Finset.sum_eq_zero fun ρ _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, ← SymmetricFunction.stableJackP_def,
        SymmetricFunction.jackInner_stableJackP_stableJackQ,
        ite_eq_right (fun h ↦ hk (congrArg Sigma.fst h).symm), mul_zero]
  · rw [ite_eq_right hmn, map_zero, LinearMap.zero_apply, hmul_deg,
      SymmetricFunction.stableJackP_def, PaperLib.SymmetricFunction.jackInner_of_ne θ (by omega)]

private lemma stableJackP_zero_eq_one {θ : ℝ} (hθ : 0 < θ) (mu : (0 : ℕ).Partition) :
    SymmetricFunction.stableJackP hθ mu = 1 := by
  have h0 : mu = Nat.Partition.indiscrete 0 := Subsingleton.elim _ _
  subst h0
  have h1 : TauCeti.stableJackP hθ (Nat.Partition.indiscrete 0) =
      stableMsymm ℝ (Nat.Partition.indiscrete 0) := by
    have hrepr := (stableMsymmBasis ℝ 0).sum_repr
      (TauCeti.stableJackP hθ (Nat.Partition.indiscrete 0))
    rw [Finset.sum_eq_single (Nat.Partition.indiscrete 0)
      (fun ν _ hν ↦ absurd (Subsingleton.elim ν _) hν)
      (fun h ↦ absurd (mem_univ _) h), stableMsymmBasis_repr_stableJackP_self, one_smul,
      stableMsymmBasis_apply] at hrepr
    exact hrepr.symm
  rw [SymmetricFunction.stableJackP_def, h1, stableMsymm_zero,
    SymmetricFunction.of_stableSymmetricOne]

/-- For $\mu = \emptyset$, $Q_{\lambda/\emptyset} = Q_\lambda$. -/
@[simp, grind =]
theorem SymmetricFunction.skewJackQ_zero_right {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) (mu : (0 : ℕ).Partition) :
    SymmetricFunction.skewJackQ hθ lam mu = SymmetricFunction.stableJackQ hθ lam := by
  refine sub_eq_zero.mp ((PaperLib.SymmetricFunction.jackInner_nondegenerate hθ.ne').1 _ fun f ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    SymmetricFunction.jackInner_skewJackQ, stableJackP_zero_eq_one hθ mu, one_mul]

/-- For $\mu = \emptyset$, $P_{\lambda/\emptyset} = P_\lambda$. -/
@[simp, grind =]
theorem SymmetricFunction.skewJackP_zero_right {θ : ℝ} (hθ : 0 < θ) {n : ℕ}
    (lam : n.Partition) (mu : (0 : ℕ).Partition) :
    SymmetricFunction.skewJackP hθ lam mu = SymmetricFunction.stableJackP hθ lam := by
  have hmu1 : SymmetricFunction.stableJackQ hθ mu = 1 := by
    rw [SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, stableJackNorm_zero hθ mu,
      inv_one, one_smul, stableJackP_zero_eq_one hθ mu]
  refine sub_eq_zero.mp ((PaperLib.SymmetricFunction.jackInner_nondegenerate hθ.ne').1 _ fun f ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero,
    SymmetricFunction.jackInner_skewJackP, hmu1, one_mul]

/-- When $\lambda = \mu$, $Q_{\lambda/\lambda} = 1$. -/
@[simp, grind =]
theorem SymmetricFunction.skewJackQ_self {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.skewJackQ hθ lam lam = 1 := by
  refine sub_eq_zero.mp ((PaperLib.SymmetricFunction.jackInner_nondegenerate hθ.ne').1 _ fun f ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SymmetricFunction.jackInner_skewJackQ]
  refine linear_eq_of_stableJackP hθ
    ((PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)).comp
      (LinearMap.mulLeft ℝ (SymmetricFunction.stableJackP hθ lam)))
    (PaperLib.SymmetricFunction.jackInner θ 1) (fun k ν ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have h1 : (1 : SymmetricFunction ℝ) =
      DirectSum.of _ 0 (stablePsumPartBases ℝ (Nat.Partition.indiscrete 0)) := by
    rw [stablePsumPart_zero_bases, SymmetricFunction.of_stableSymmetricOne]
  cases k with
  | zero =>
    rw [stableJackP_zero_eq_one hθ ν, mul_one,
      PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ lam),
      SymmetricFunction.jackInner_stableJackP_stableJackQ, ite_eq_left rfl, h1,
      PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_stablePsumPart, ite_eq_left rfl]
    simp [zPart_def]
  | succ k =>
    have hmul : SymmetricFunction.stableJackP hθ lam * SymmetricFunction.stableJackP hθ ν =
        DirectSum.of _ (n + (k + 1)) (GradedMonoid.GMul.mul (TauCeti.stableJackP hθ lam)
          (TauCeti.stableJackP hθ ν)) := by
      rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def, DirectSum.of_mul_of]
    rw [hmul, h1, SymmetricFunction.stableJackQ_def, SymmetricFunction.stableJackP_def,
      PaperLib.SymmetricFunction.jackInner_of_ne θ (by omega),
      PaperLib.SymmetricFunction.jackInner_of_ne θ (Nat.succ_ne_zero k).symm]

/-- When $\lambda = \mu$, $P_{\lambda/\lambda} = 1$. -/
@[simp, grind =]
theorem SymmetricFunction.skewJackP_self {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.skewJackP hθ lam lam = 1 := by
  refine sub_eq_zero.mp ((PaperLib.SymmetricFunction.jackInner_nondegenerate hθ.ne').1 _ fun f ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SymmetricFunction.jackInner_skewJackP]
  refine linear_eq_of_stableJackQ hθ
    ((PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)).comp
      (LinearMap.mulLeft ℝ (SymmetricFunction.stableJackQ hθ lam)))
    (PaperLib.SymmetricFunction.jackInner θ 1) (fun k ν ↦ ?_) f
  dsimp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
  have h1 : (1 : SymmetricFunction ℝ) =
      DirectSum.of _ 0 (stablePsumPartBases ℝ (Nat.Partition.indiscrete 0)) := by
    rw [stablePsumPart_zero_bases, SymmetricFunction.of_stableSymmetricOne]
  cases k with
  | zero =>
    have hν1 : SymmetricFunction.stableJackQ hθ ν = 1 := by
      rw [SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, stableJackNorm_zero hθ ν,
        inv_one, one_smul, stableJackP_zero_eq_one hθ ν]
    rw [hν1, mul_one, SymmetricFunction.jackInner_stableJackP_stableJackQ, ite_eq_left rfl, h1,
      PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_stablePsumPart, ite_eq_left rfl]
    simp [zPart_def]
  | succ k =>
    have hmul : SymmetricFunction.stableJackQ hθ lam * SymmetricFunction.stableJackQ hθ ν =
        DirectSum.of _ (n + (k + 1)) (GradedMonoid.GMul.mul (TauCeti.stableJackQ hθ lam)
          (TauCeti.stableJackQ hθ ν)) := by
      rw [SymmetricFunction.stableJackQ_def, SymmetricFunction.stableJackQ_def, DirectSum.of_mul_of]
    rw [hmul, h1, SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackQ_def,
      PaperLib.SymmetricFunction.jackInner_of_ne θ (by omega),
      PaperLib.SymmetricFunction.jackInner_of_ne θ (Nat.succ_ne_zero k).symm]

/-- $\omega_\theta$ duality for skew Jack functions:
$\omega_\theta(Q_{\lambda/\mu}(\cdot; \theta)) = P_{\lambda'/\mu'}(\cdot; \theta^{-1})$. -/
theorem SymmetricFunction.omegaTheta_skewJackQ {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    PaperLib.SymmetricFunction.omegaTheta θ (SymmetricFunction.skewJackQ hθ lam mu) =
      SymmetricFunction.skewJackP (inv_pos.mpr hθ) lam.conjugate mu.conjugate := by
  refine sub_eq_zero.mp
    ((PaperLib.SymmetricFunction.jackInner_nondegenerate (inv_ne_zero hθ.ne')).1 _ fun f ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, SymmetricFunction.jackInner_skewJackP]
  have h1 := PaperLib.SymmetricFunction.jackInner_omegaTheta hθ.ne'
    (SymmetricFunction.skewJackQ hθ lam mu) (PaperLib.SymmetricFunction.omegaTheta θ⁻¹ f)
  have hinv : PaperLib.SymmetricFunction.omegaTheta θ
      (PaperLib.SymmetricFunction.omegaTheta θ⁻¹ f) = f := by
    simpa [AlgEquiv.trans_apply, inv_inv] using
      DFunLike.congr_fun (PaperLib.SymmetricFunction.omegaTheta_comp_inv (inv_ne_zero hθ.ne')) f
  rw [hinv, SymmetricFunction.jackInner_skewJackQ] at h1
  rw [h1]
  have h2 := PaperLib.SymmetricFunction.jackInner_omegaTheta hθ.ne'
    (SymmetricFunction.stableJackQ hθ lam)
    (SymmetricFunction.stableJackP hθ mu * PaperLib.SymmetricFunction.omegaTheta θ⁻¹ f)
  rw [SymmetricFunction.omegaTheta_stableJackQ hθ, map_mul,
    SymmetricFunction.omegaTheta_stableJackP hθ, hinv] at h2
  exact h2.symm

/-- $\omega_\theta$ duality for $P$-skew Jack functions:
$\omega_\theta(P_{\lambda/\mu}(\cdot; \theta)) = Q_{\lambda'/\mu'}(\cdot; \theta^{-1})$. -/
theorem SymmetricFunction.omegaTheta_skewJackP {θ : ℝ} (hθ : 0 < θ) {n m : ℕ}
    (lam : n.Partition) (mu : m.Partition) :
    PaperLib.SymmetricFunction.omegaTheta θ (SymmetricFunction.skewJackP hθ lam mu) =
      SymmetricFunction.skewJackQ (inv_pos.mpr hθ) lam.conjugate mu.conjugate := by
  have h := congrArg (PaperLib.SymmetricFunction.omegaTheta θ)
    (SymmetricFunction.omegaTheta_skewJackQ (inv_pos.mpr hθ) lam.conjugate mu.conjugate)
  have hinv : PaperLib.SymmetricFunction.omegaTheta θ (PaperLib.SymmetricFunction.omegaTheta θ⁻¹
      (SymmetricFunction.skewJackQ (inv_pos.mpr hθ) lam.conjugate mu.conjugate)) =
      SymmetricFunction.skewJackQ (inv_pos.mpr hθ) lam.conjugate mu.conjugate := by
    simpa [AlgEquiv.trans_apply, inv_inv] using
      DFunLike.congr_fun (PaperLib.SymmetricFunction.omegaTheta_comp_inv (inv_ne_zero hθ.ne')) _
  rw [hinv, _root_.Nat.Partition.conjugate_conjugate,
    _root_.Nat.Partition.conjugate_conjugate] at h
  have hθ_eq : SymmetricFunction.skewJackP (inv_pos.mpr (inv_pos.mpr hθ)) lam mu =
      SymmetricFunction.skewJackP hθ lam mu := by
    have hi : θ⁻¹⁻¹ = θ := inv_inv θ
    congr!
  rw [hθ_eq] at h
  exact h.symm

end SkewJack

/-! ### 2. Hopf Adjointness, Alphabet Splitting, and Skew Cauchy Identity -/

section AlphabetSplitting

/-- Tensor-square Jack inner product on `SymmetricFunction.BiSym ℝ`, satisfying
$\langle f_1 \otimes f_2, g_1 \otimes g_2 \rangle_{\theta, 2}
= \langle f_1, g_1 \rangle_\theta \langle f_2, g_2 \rangle_\theta$. -/
noncomputable def jackInner₂ (θ : ℝ) : LinearMap.BilinForm ℝ (SymmetricFunction.BiSym ℝ) :=
  (TensorProduct.map₂ (PaperLib.SymmetricFunction.jackInner θ)
    (PaperLib.SymmetricFunction.jackInner θ)).compr₂
    (LinearMap.mul' ℝ ℝ)

/-- Evaluation of `jackInner₂` on pure tensors. -/
@[simp, grind =]
theorem jackInner₂_tmul (θ : ℝ) (f₁ f₂ g₁ g₂ : SymmetricFunction ℝ) :
    jackInner₂ θ (f₁ ⊗ₜ[ℝ] f₂) (g₁ ⊗ₜ[ℝ] g₂) =
      PaperLib.SymmetricFunction.jackInner θ f₁ g₁ *
        PaperLib.SymmetricFunction.jackInner θ f₂ g₂ := by
  rfl

private lemma of_stablePsumPart_eq_prod_subset {n : ℕ} (μ : n.Partition) (S : Finset ℕ)
    (hS : μ.parts.toFinset ⊆ S) (hpos : ∀ k ∈ S, k ≠ 0) :
    (DirectSum.of _ n (stablePsumPartBases ℝ μ) : SymmetricFunction ℝ) =
      ∏ k ∈ S.attach,
        (DirectSum.of _ k.1 (stablePsum ℝ (hpos k.1 k.2)) : SymmetricFunction ℝ) ^
          (μ.parts.count k.1) := by
  have hmul : ∀ (s : Multiset ℕ) (hs : ∀ k ∈ s, 0 < k) (hsS : ∀ k ∈ s, k ∈ S),
      (Multiset.pmap (fun k hk ↦ (DirectSum.of _ k
          (stablePsum ℝ (Nat.pos_iff_ne_zero.mp hk)) : SymmetricFunction ℝ)) s hs).prod =
        ∏ k ∈ S.attach,
          (DirectSum.of _ k.1 (stablePsum ℝ (hpos k.1 k.2)) : SymmetricFunction ℝ) ^
            (s.count k.1) := by
    intro s
    induction s using Multiset.induction with
    | empty => intro _ _; simp
    | cons x s ih =>
      intro hs hsS
      have hx0 : 0 < x := hs x (Multiset.mem_cons_self x s)
      have hxS : x ∈ S := hsS x (Multiset.mem_cons_self x s)
      rw [Multiset.pmap_cons, Multiset.prod_cons,
        ih (fun y hy ↦ hs y (Multiset.mem_cons_of_mem hy))
          (fun y hy ↦ hsS y (Multiset.mem_cons_of_mem hy))]
      let x₀ : {k // k ∈ S} := ⟨x, hxS⟩
      rw [← Finset.mul_prod_erase S.attach _ (mem_attach S x₀),
        ← Finset.mul_prod_erase S.attach (fun k : {k // k ∈ S} ↦
          (DirectSum.of _ k.1 (stablePsum ℝ (hpos k.1 k.2)) : SymmetricFunction ℝ) ^
            ((x ::ₘ s).count k.1)) (mem_attach S x₀)]
      rw [← mul_assoc]
      congr 1
      · simp only [x₀, Multiset.count_cons_self, pow_succ']
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne : k.1 ≠ x := fun h ↦ (mem_erase.mp hk).1 (Subtype.ext h)
        rw [Multiset.count_cons_of_ne hne]
  rw [SymmetricFunction.of_stablePsumPart_bases]
  exact hmul μ.parts (fun _ hk ↦ μ.parts_pos hk)
    (fun k hk ↦ hS (Multiset.mem_toFinset.mpr hk))

private noncomputable def partOfSubFinsetFun {S : Finset ℕ} (hpos : ∀ k ∈ S, k ≠ 0)
    (u : {k // k ∈ S} → ℕ) :
    (∑ k : {k // k ∈ S}, u k * k.1).Partition where
  parts := ∑ k : {k // k ∈ S}, Multiset.replicate (u k) k.1
  parts_pos := fun hx ↦ by
    rw [Multiset.mem_sum] at hx
    obtain ⟨k, _, hk⟩ := hx
    rw [(Multiset.mem_replicate.mp hk).2]
    exact Nat.pos_of_ne_zero (hpos k.1 k.2)
  parts_sum := by simp [Multiset.sum_sum, smul_eq_mul]

private lemma count_partOfSubFinsetFun {S : Finset ℕ} (hpos : ∀ k ∈ S, k ≠ 0)
    (u : {k // k ∈ S} → ℕ) (k : {k // k ∈ S}) :
    (partOfSubFinsetFun hpos u).parts.count k.1 = u k := by
  rw [partOfSubFinsetFun, Multiset.count_sum', Finset.sum_eq_single k]
  · simp
  · intro j _ hj
    rw [Multiset.count_replicate, ite_eq_right (fun h ↦ hj (Subtype.ext h))]
  · intro h; exact absurd (mem_univ k) h

private lemma toFinset_partOfSubFinsetFun_subset {S : Finset ℕ} (hpos : ∀ k ∈ S, k ≠ 0)
    (u : {k // k ∈ S} → ℕ) :
    (partOfSubFinsetFun hpos u).parts.toFinset ⊆ S := by
  intro x hx
  rw [Multiset.mem_toFinset, partOfSubFinsetFun, Multiset.mem_sum] at hx
  obtain ⟨k, _, hk⟩ := hx
  rw [(Multiset.mem_replicate.mp hk).2]
  exact k.2

private lemma prod_psum_eq_of_partOfSubFinsetFun {S : Finset ℕ} (hpos : ∀ k ∈ S, k ≠ 0)
    (u : {k // k ∈ S} → ℕ) :
    ∏ k ∈ S.attach,
        (DirectSum.of _ k.1 (stablePsum ℝ (hpos k.1 k.2)) : SymmetricFunction ℝ) ^ (u k) =
      DirectSum.of _ (∑ k : {k // k ∈ S}, u k * k.1)
        (stablePsumPartBases ℝ (partOfSubFinsetFun hpos u)) := by
  rw [of_stablePsumPart_eq_prod_subset (partOfSubFinsetFun hpos u) S
    (toFinset_partOfSubFinsetFun_subset hpos u) hpos]
  exact Finset.prod_congr rfl fun k _ ↦ by rw [count_partOfSubFinsetFun]

private lemma jackInner₂_addXY_stablePsumPart (θ : ℝ) {n a b : ℕ}
    (μ : n.Partition) (α : a.Partition) (β : b.Partition) :
    jackInner₂ θ (SymmetricFunction.addXY ℝ (DirectSum.of _ n (stablePsumPartBases ℝ μ)))
      (DirectSum.of _ a (stablePsumPartBases ℝ α) ⊗ₜ[ℝ]
        DirectSum.of _ b (stablePsumPartBases ℝ β)) =
    PaperLib.SymmetricFunction.jackInner θ (DirectSum.of _ n (stablePsumPartBases ℝ μ))
      (DirectSum.of _ a (stablePsumPartBases ℝ α) *
        DirectSum.of _ b (stablePsumPartBases ℝ β)) := by
  let γ : (a + b).Partition :=
    { parts := α.parts + β.parts
      parts_pos := fun hx ↦ by
        rcases Multiset.mem_add.mp hx with hx | hx
        · exact α.parts_pos hx
        · exact β.parts_pos hx
      parts_sum := by rw [Multiset.sum_add, α.parts_sum, β.parts_sum] }
  let S : Finset ℕ := μ.parts.toFinset ∪ α.parts.toFinset ∪ β.parts.toFinset
  have hS_μ : μ.parts.toFinset ⊆ S :=
    Finset.subset_union_left.trans Finset.subset_union_left
  have hS_α : α.parts.toFinset ⊆ S :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hS_β : β.parts.toFinset ⊆ S := Finset.subset_union_right
  have hpos : ∀ k ∈ S, k ≠ 0 := by
    intro k hk
    simp only [S, mem_union, Multiset.mem_toFinset] at hk
    rcases hk with (hk | hk) | hk
    · exact (μ.parts_pos hk).ne'
    · exact (α.parts_pos hk).ne'
    · exact (β.parts_pos hk).ne'
  have hS_γ : γ.parts.toFinset ⊆ S := by
    intro x hx
    rw [Multiset.mem_toFinset] at hx
    rcases Multiset.mem_add.mp hx with hx | hx
    · exact hS_α (Multiset.mem_toFinset.mpr hx)
    · exact hS_β (Multiset.mem_toFinset.mpr hx)
  have hmul_p : (DirectSum.of _ a (stablePsumPartBases ℝ α) : SymmetricFunction ℝ) *
        DirectSum.of _ b (stablePsumPartBases ℝ β) =
      DirectSum.of _ (a + b) (stablePsumPartBases ℝ γ) := by
    rw [of_stablePsumPart_eq_prod_subset α S hS_α hpos,
      of_stablePsumPart_eq_prod_subset β S hS_β hpos,
      of_stablePsumPart_eq_prod_subset γ S hS_γ hpos, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k _ ↦ by simp only [γ, Multiset.count_add, pow_add]
  have hRHS : PaperLib.SymmetricFunction.jackInner θ (DirectSum.of _ n (stablePsumPartBases ℝ μ))
        (DirectSum.of _ a (stablePsumPartBases ℝ α) * DirectSum.of _ b (stablePsumPartBases ℝ β)) =
      if n = a + b then
        if μ.parts = α.parts + β.parts then
          (zPart γ : ℝ) * θ ^ (-(γ.parts.card : ℤ))
        else 0
      else 0 := by
    rw [hmul_p, PaperLib.SymmetricFunction.jackInner_of_of]
    split_ifs with hnm hparts
    · subst hnm
      have hμγ : μ = γ := by ext1; exact hparts
      subst hμγ; simp [stableJackInner_stablePsumPart]
    · subst hnm
      have hμγ : μ ≠ γ := fun h ↦ hparts (congrArg Nat.Partition.parts h)
      simp [stableJackInner_stablePsumPart, hμγ]
    · rfl
  let c : {k // k ∈ S} → ℕ := fun k ↦ μ.parts.count k.1
  let pGen (k : {k // k ∈ S}) : SymmetricFunction ℝ :=
    DirectSum.of _ k.1 (stablePsum ℝ (hpos k.1 k.2))
  have hpow_binom : ∀ k : {k // k ∈ S},
      (SymmetricFunction.addXY ℝ (pGen k)) ^ (c k) =
        ∑ j ∈ Finset.range (c k + 1),
          ((c k).choose j : ℝ) • ((pGen k ^ j) ⊗ₜ[ℝ] (pGen k ^ (c k - j))) := fun k ↦ by
    rw [SymmetricFunction.addXY_of_stablePsum, ← SymmetricFunction.inlX_apply,
      ← SymmetricFunction.inrY_apply]
    have hcomm : Commute (SymmetricFunction.inlX ℝ (pGen k))
        (SymmetricFunction.inrY ℝ (pGen k)) := by
      rw [Commute, SemiconjBy, SymmetricFunction.inlX_mul_inrY, SymmetricFunction.inrY_mul_inlX]
    rw [hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← map_pow (SymmetricFunction.inlX ℝ), ← map_pow (SymmetricFunction.inrY ℝ),
      SymmetricFunction.inlX_mul_inrY, Nat.cast_smul_eq_nsmul, nsmul_eq_mul']
  let Box : Finset ({k // k ∈ S} → ℕ) :=
    Fintype.piFinset fun k : {k // k ∈ S} ↦ Finset.range (c k + 1)
  have hsmul_tmul_prod : ∀ (s : Finset {k // k ∈ S}) (r : {k // k ∈ S} → ℝ)
      (φ ψ : {k // k ∈ S} → SymmetricFunction ℝ),
      ∏ k ∈ s, (r k • (φ k ⊗ₜ[ℝ] ψ k)) =
        (∏ k ∈ s, r k) • ((∏ k ∈ s, φ k) ⊗ₜ[ℝ] (∏ k ∈ s, ψ k)) := by
    intro s r φ ψ
    induction s using Finset.cons_induction with
    | empty =>
      rw [Finset.prod_empty, Finset.prod_empty, Finset.prod_empty, Finset.prod_empty,
        one_smul, Algebra.TensorProduct.one_def]
    | cons a s ha ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, Finset.prod_cons, ih,
        smul_mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
  have hadd_expand : SymmetricFunction.addXY ℝ (DirectSum.of _ n (stablePsumPartBases ℝ μ)) =
      ∑ u ∈ Box,
        (∏ k : {k // k ∈ S}, ((c k).choose (u k) : ℝ)) •
          ((DirectSum.of _ (∑ k : {k // k ∈ S}, u k * k.1)
              (stablePsumPartBases ℝ (partOfSubFinsetFun hpos u))) ⊗ₜ[ℝ]
            (DirectSum.of _ (∑ k : {k // k ∈ S}, (c k - u k) * k.1)
              (stablePsumPartBases ℝ (partOfSubFinsetFun hpos (fun k ↦ c k - u k))))) := by
    rw [of_stablePsumPart_eq_prod_subset μ S hS_μ hpos, map_prod, Finset.attach_eq_univ]
    have hstep1 : ∏ k : {k // k ∈ S}, SymmetricFunction.addXY ℝ (pGen k ^ c k) =
        ∏ k : {k // k ∈ S},
          ∑ j ∈ Finset.range (c k + 1),
            (((c k).choose j : ℝ) • ((pGen k ^ j) ⊗ₜ[ℝ] (pGen k ^ (c k - j))) :
              SymmetricFunction.BiSym ℝ) :=
      Finset.prod_congr rfl fun k _ ↦ by rw [map_pow, hpow_binom k]
    have hstep2 := Finset.prod_univ_sum (R := SymmetricFunction.BiSym ℝ)
      (fun k : {k // k ∈ S} ↦ Finset.range (c k + 1))
      (fun k j ↦ ((c k).choose j : ℝ) • ((pGen k ^ j) ⊗ₜ[ℝ] (pGen k ^ (c k - j))))
    rw [hstep1, hstep2]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hl := prod_psum_eq_of_partOfSubFinsetFun hpos u
    have hr := prod_psum_eq_of_partOfSubFinsetFun hpos (fun k ↦ c k - u k)
    rw [Finset.attach_eq_univ] at hl hr
    rw [hsmul_tmul_prod Finset.univ _ (fun k ↦ pGen k ^ u k) (fun k ↦ pGen k ^ (c k - u k)),
      hl, hr]
  rw [hadd_expand, hRHS, map_sum, LinearMap.sum_apply]
  let u₀ : {k // k ∈ S} → ℕ := fun k ↦ α.parts.count k.1
  by_cases hparts : μ.parts = α.parts + β.parts
  · have hn_eq : n = a + b := by
      rw [← μ.parts_sum, hparts, Multiset.sum_add, α.parts_sum, β.parts_sum]
    rw [ite_eq_left hn_eq, ite_eq_left hparts]
    have hu₀_mem : u₀ ∈ Box := by
      refine Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr ?_
      simp only [u₀, c, hparts, Multiset.count_add]; omega
    have hsub_u₀ : (fun k : {k // k ∈ S} ↦ c k - u₀ k) = fun k ↦ β.parts.count k.1 := by
      funext k; simp only [c, u₀, hparts, Multiset.count_add, Nat.add_sub_cancel_left]
    rw [Finset.sum_eq_single_of_mem u₀ hu₀_mem]
    · rw [map_smul, LinearMap.smul_apply, smul_eq_mul, jackInner₂_tmul]
      have hα_parts : (partOfSubFinsetFun hpos u₀).parts = α.parts := by
        ext x
        by_cases hx : x ∈ S
        · exact count_partOfSubFinsetFun hpos u₀ ⟨x, hx⟩
        · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
          · exact fun hm ↦ hx (hS_α (Multiset.mem_toFinset.mpr hm))
          · exact fun hm ↦ hx (toFinset_partOfSubFinsetFun_subset hpos u₀
              (Multiset.mem_toFinset.mpr hm))
      have hβ_parts : (partOfSubFinsetFun hpos (fun k ↦ c k - u₀ k)).parts = β.parts := by
        ext x
        by_cases hx : x ∈ S
        · rw [count_partOfSubFinsetFun hpos (fun k ↦ c k - u₀ k) ⟨x, hx⟩]
          exact congrFun hsub_u₀ ⟨x, hx⟩
        · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem]
          · exact fun hm ↦ hx (hS_β (Multiset.mem_toFinset.mpr hm))
          · exact fun hm ↦ hx (toFinset_partOfSubFinsetFun_subset hpos _
              (Multiset.mem_toFinset.mpr hm))
      have hpair_part : ∀ {d : ℕ} (v : {k // k ∈ S} → ℕ) (π : d.Partition),
          (partOfSubFinsetFun hpos v).parts = π.parts →
          PaperLib.SymmetricFunction.jackInner θ
            (DirectSum.of _ (∑ k : {k // k ∈ S}, v k * k.1)
              (stablePsumPartBases ℝ (partOfSubFinsetFun hpos v)))
            (DirectSum.of _ d (stablePsumPartBases ℝ π)) =
            (zPart π : ℝ) * θ ^ (-(π.parts.card : ℤ)) := by
        intro d v π hvp
        have hd_eq : ∑ k : {k // k ∈ S}, v k * k.1 = d := by
          rw [← (partOfSubFinsetFun hpos v).parts_sum, hvp, π.parts_sum]
        cases hd_eq
        have heq : partOfSubFinsetFun hpos v = π := by ext1; exact hvp
        rw [heq, PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_stablePsumPart,
          ite_eq_left rfl]
      rw [hpair_part u₀ α hα_parts, hpair_part (fun k ↦ c k - u₀ k) β hβ_parts]
      have hz_prod : (∏ k : {k // k ∈ S}, ((c k).choose (u₀ k) : ℝ)) *
            ((zPart α : ℝ) * (zPart β : ℝ)) = (zPart γ : ℝ) := by
        rw [zPart_eq_prod_of_subset α hS_α, zPart_eq_prod_of_subset β hS_β,
          zPart_eq_prod_of_subset γ hS_γ, Nat.cast_prod, Nat.cast_prod, Nat.cast_prod,
          ← Finset.prod_attach S, ← Finset.prod_attach S, ← Finset.prod_attach S,
          Finset.attach_eq_univ, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        have hck : c k = α.parts.count k.1 + β.parts.count k.1 := by
          simp only [c, hparts, Multiset.count_add]
        have hγk : γ.parts.count k.1 = α.parts.count k.1 + β.parts.count k.1 := by
          simp only [γ, Multiset.count_add]
        have hchoose_mul : (c k).choose (u₀ k) *
              ((u₀ k).factorial * (β.parts.count k.1).factorial) =
            (γ.parts.count k.1).factorial := by
          simp only [u₀]
          rw [hck, hγk, add_comm (α.parts.count k.1), ← mul_assoc,
            mul_right_comm _ (α.parts.count k.1).factorial,
            Nat.add_choose_mul_factorial_mul_factorial, add_comm]
        have hchoose_cast : ((c k).choose (u₀ k) : ℝ) *
              (((u₀ k).factorial : ℝ) * ((β.parts.count k.1).factorial : ℝ)) =
            ((γ.parts.count k.1).factorial : ℝ) := by exact_mod_cast hchoose_mul
        simp only [u₀] at hchoose_cast ⊢
        push_cast
        calc ((c k).choose (α.parts.count k.1) : ℝ) *
              (((k.1 : ℝ) ^ α.parts.count k.1 * ((α.parts.count k.1).factorial : ℝ)) *
                ((k.1 : ℝ) ^ β.parts.count k.1 * ((β.parts.count k.1).factorial : ℝ)))
            = ((k.1 : ℝ) ^ α.parts.count k.1 * (k.1 : ℝ) ^ β.parts.count k.1) *
                (((c k).choose (α.parts.count k.1) : ℝ) *
                  (((α.parts.count k.1).factorial : ℝ) *
                    ((β.parts.count k.1).factorial : ℝ))) := by ring
          _ = (k.1 : ℝ) ^ γ.parts.count k.1 * ((γ.parts.count k.1).factorial : ℝ) := by
              rw [← pow_add, ← hγk, hchoose_cast]
      have hcard_γ : (-(α.parts.card : ℤ)) + (-(β.parts.card : ℤ)) = -(γ.parts.card : ℤ) := by
        simp only [γ, Multiset.card_add, Nat.cast_add]; omega
      by_cases hθ0 : θ = 0
      · subst hθ0
        by_cases hγ0 : γ.parts.card = 0
        · have hαβ0 : α.parts.card + β.parts.card = 0 := by simpa [γ] using hγ0
          have hα0 : α.parts.card = 0 := by omega
          have hβ0 : β.parts.card = 0 := by omega
          rw [hα0, hβ0, hγ0]
          simp only [CharP.cast_eq_zero, neg_zero, zpow_zero, mul_one]
          exact hz_prod
        · have hneg : (-(γ.parts.card : ℤ)) ≠ 0 := by omega
          rw [zero_zpow _ hneg, mul_zero]
          by_cases hα0 : α.parts.card = 0
          · have hβne : (-(β.parts.card : ℤ)) ≠ 0 := by
              have : α.parts.card + β.parts.card = γ.parts.card := by simp [γ]
              omega
            rw [zero_zpow _ hβne]; ring
          · have hαne : (-(α.parts.card : ℤ)) ≠ 0 := by omega
            rw [zero_zpow _ hαne]; ring
      · have hθ_mul : θ ^ (-(α.parts.card : ℤ)) * θ ^ (-(β.parts.card : ℤ)) =
            θ ^ (-(γ.parts.card : ℤ)) := by
          rw [← zpow_add₀ hθ0, hcard_γ]
        calc (∏ k : {k // k ∈ S}, ((c k).choose (u₀ k) : ℝ)) *
              (((zPart α : ℝ) * θ ^ (-(α.parts.card : ℤ))) *
                ((zPart β : ℝ) * θ ^ (-(β.parts.card : ℤ))))
            = ((∏ k : {k // k ∈ S}, ((c k).choose (u₀ k) : ℝ)) *
                ((zPart α : ℝ) * (zPart β : ℝ))) *
                (θ ^ (-(α.parts.card : ℤ)) * θ ^ (-(β.parts.card : ℤ))) := by ring
          _ = (zPart γ : ℝ) * θ ^ (-(γ.parts.card : ℤ)) := by rw [hz_prod, hθ_mul]
    · intro u _ hu_ne
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, jackInner₂_tmul]
      have hexists : ∃ k : {k // k ∈ S}, u k ≠ u₀ k := by
        by_contra hall; push Not at hall; exact hu_ne (funext hall)
      obtain ⟨k, hk_ne⟩ := hexists
      have hα_zero : ∀ {d : ℕ} (π : d.Partition), u k ≠ π.parts.count k.1 →
          PaperLib.SymmetricFunction.jackInner θ
            (DirectSum.of _ (∑ j : {k // k ∈ S}, u j * j.1)
              (stablePsumPartBases ℝ (partOfSubFinsetFun hpos u)))
            (DirectSum.of _ d (stablePsumPartBases ℝ π)) = 0 := by
        intro d π hne
        by_cases hdeg : ∑ j : {k // k ∈ S}, u j * j.1 = d
        · cases hdeg
          rw [PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_stablePsumPart,
            ite_eq_right fun heq ↦ hne ?_]
          simpa [count_partOfSubFinsetFun] using congrArg (fun p : _ ↦ p.parts.count k.1) heq
        · exact PaperLib.SymmetricFunction.jackInner_of_ne θ hdeg _ _
      rw [hα_zero α hk_ne, zero_mul, mul_zero]
  · have hrhs0 : (if n = a + b then
        if μ.parts = α.parts + β.parts then (zPart γ : ℝ) * θ ^ (-(γ.parts.card : ℤ))
        else 0 else 0) = 0 := by
      rw [ite_eq_right hparts, ite_self]
    rw [hrhs0]
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, jackInner₂_tmul]
    have hzero_pair : ∀ {d : ℕ} (v : {k // k ∈ S} → ℕ) (π : d.Partition) (k : {k // k ∈ S}),
        v k ≠ π.parts.count k.1 →
        PaperLib.SymmetricFunction.jackInner θ
          (DirectSum.of _ (∑ j : {k // k ∈ S}, v j * j.1)
            (stablePsumPartBases ℝ (partOfSubFinsetFun hpos v)))
          (DirectSum.of _ d (stablePsumPartBases ℝ π)) = 0 := by
      intro d v π k hk_ne
      by_cases hdeg : ∑ j : {k // k ∈ S}, v j * j.1 = d
      · cases hdeg
        rw [PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_stablePsumPart,
          ite_eq_right fun heq ↦ hk_ne ?_]
        simpa [count_partOfSubFinsetFun] using congrArg (fun p : _ ↦ p.parts.count k.1) heq
      · exact PaperLib.SymmetricFunction.jackInner_of_ne θ hdeg _ _
    by_cases hu_eq : ∀ k : {k // k ∈ S}, u k = α.parts.count k.1
    · have hv_ne : ∃ k : {k // k ∈ S}, c k - u k ≠ β.parts.count k.1 := by
        by_contra hall; push Not at hall; apply hparts; ext x
        by_cases hx : x ∈ S
        · have hu_x : u ⟨x, hx⟩ = α.parts.count x := hu_eq ⟨x, hx⟩
          have hb_x : c ⟨x, hx⟩ - u ⟨x, hx⟩ = β.parts.count x := hall ⟨x, hx⟩
          have hle_x : u ⟨x, hx⟩ ≤ c ⟨x, hx⟩ :=
            Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hu ⟨x, hx⟩))
          have hc_x : c ⟨x, hx⟩ = μ.parts.count x := rfl
          rw [Multiset.count_add]; omega
        · rw [Multiset.count_add,
            Multiset.count_eq_zero_of_notMem (fun hm ↦ hx (hS_μ (Multiset.mem_toFinset.mpr hm))),
            Multiset.count_eq_zero_of_notMem (fun hm ↦ hx (hS_α (Multiset.mem_toFinset.mpr hm))),
            Multiset.count_eq_zero_of_notMem (fun hm ↦ hx (hS_β (Multiset.mem_toFinset.mpr hm)))]
      obtain ⟨k, hk_ne⟩ := hv_ne
      rw [hzero_pair _ β k hk_ne, mul_zero, mul_zero]
    · push Not at hu_eq
      obtain ⟨k, hk_ne⟩ := hu_eq
      rw [hzero_pair u α k hk_ne, zero_mul, mul_zero]

/-- **Hopf adjointness of `addXY` under `jackInner θ`**: for all $f, g, h \in \Lambda_{\mathbb{R}}$,
$$\langle \Delta(f), g \otimes h \rangle_{\theta, 2} = \langle f, g h \rangle_\theta.$$ -/
theorem jackInner₂_addXY (θ : ℝ) (f g h : SymmetricFunction ℝ) :
    jackInner₂ θ (SymmetricFunction.addXY ℝ f) (g ⊗ₜ[ℝ] h) =
      PaperLib.SymmetricFunction.jackInner θ f (g * h) := by
  have hdecomp : ∀ {k : ℕ} (x : stableSymmetricSubmodule ℝ k),
      (DirectSum.of _ k x : SymmetricFunction ℝ) =
        ∑ μ : k.Partition, (stablePsumBasis ℝ k).repr x μ •
          DirectSum.of _ k (stablePsumPartBases ℝ μ) := fun x ↦ by
    conv_lhs => rw [← (stablePsumBasis ℝ _).sum_repr x, ← DirectSum.lof_eq_of (R := ℝ)]
    simp only [map_sum, map_smul, DirectSum.lof_eq_of, stablePsumBasis_apply]
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]
  | of n f₀ =>
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => rw [TensorProduct.add_tmul, add_mul, map_add, map_add, ih₁, ih₂]
    | of a g₀ =>
      induction h using DirectSum.induction_on with
      | zero => simp
      | add h₁ h₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, mul_add, map_add, map_add, ih₁, ih₂]
      | of b h₀ =>
        rw [hdecomp f₀, map_sum (SymmetricFunction.addXY ℝ), map_sum, LinearMap.sum_apply,
          map_sum, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun μ _ ↦ ?_
        rw [map_smul (SymmetricFunction.addXY ℝ), map_smul, LinearMap.smul_apply,
          map_smul, LinearMap.smul_apply]
        congr 1
        rw [hdecomp g₀, TensorProduct.sum_tmul, Finset.sum_mul, map_sum, map_sum]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← TensorProduct.smul_tmul', Algebra.smul_mul_assoc, map_smul, map_smul]
        congr 1
        rw [hdecomp h₀, TensorProduct.tmul_sum, Finset.mul_sum, map_sum, map_sum]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [TensorProduct.tmul_smul, Algebra.mul_smul_comm, map_smul, map_smul,
          jackInner₂_addXY_stablePsumPart]

private lemma biSym_eq_of_jackInner₂_eq {θ : ℝ} (hθ : 0 < θ)
    (x y : SymmetricFunction.BiSym ℝ)
    (hxy : ∀ f g : SymmetricFunction ℝ, jackInner₂ θ x (f ⊗ₜ[ℝ] g) = jackInner₂ θ y (f ⊗ₜ[ℝ] g)) :
    x = y := by
  let B : Module.Basis (Σ k : ℕ, k.Partition) ℝ (SymmetricFunction ℝ) :=
    DFinsupp.basis fun k : ℕ ↦ stableJackPBasis hθ k
  have hB : ∀ p : Σ k : ℕ, k.Partition, B p = SymmetricFunction.stableJackP hθ p.2 := fun p ↦ by
    change ((DFinsupp.mapRange.linearEquiv fun k ↦ (stableJackPBasis hθ k).repr).trans
        (sigmaFinsuppLequivDFinsupp ℝ).symm).symm (Finsupp.single p 1) =
      DirectSum.of (fun k ↦ stableSymmetricSubmodule ℝ k) p.1 (TauCeti.stableJackP hθ p.2)
    rw [LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
    change (DFinsupp.mapRange.linearEquiv fun k ↦ (stableJackPBasis hθ k).repr).symm
        (sigmaFinsuppEquivDFinsupp (Finsupp.single p 1)) = _
    rw [sigmaFinsuppEquivDFinsupp_single, DFinsupp.mapRange.linearEquiv_symm,
      DFinsupp.mapRange.linearEquiv_apply, DFinsupp.mapRange_single,
      Module.Basis.repr_symm_single_one, stableJackPBasis_apply]
    rfl
  let B2 := B.tensorProduct B
  suffices hrepr : B2.repr (x - y) = 0 by
    apply sub_eq_zero.mp
    rw [← B2.linearCombination_repr (x - y), hrepr, map_zero]
  ext ⟨p, q⟩
  have h0 : jackInner₂ θ (x - y) (SymmetricFunction.stableJackQ hθ p.2 ⊗ₜ[ℝ]
      SymmetricFunction.stableJackQ hθ q.2) = 0 := by
    rw [map_sub, LinearMap.sub_apply, hxy, sub_self]
  conv_lhs at h0 => rw [← B2.linearCombination_repr (x - y)]
  rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, LinearMap.sum_apply] at h0
  have hterm : ∀ pq ∈ (B2.repr (x - y)).support,
      jackInner₂ θ ((B2.repr (x - y)) pq • B2 pq)
        (SymmetricFunction.stableJackQ hθ p.2 ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ q.2) =
      if pq = (p, q) then (B2.repr (x - y)) pq else 0 := fun ⟨p', q'⟩ _ ↦ by
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Module.Basis.tensorProduct_apply,
      hB p', hB q', jackInner₂_tmul, SymmetricFunction.jackInner_stableJackP_stableJackQ,
      SymmetricFunction.jackInner_stableJackP_stableJackQ]
    have hp : (⟨p'.1, p'.2⟩ : Σ k : ℕ, k.Partition) = ⟨p.1, p.2⟩ ↔ p' = p := by
      cases p'; cases p; rfl
    have hq : (⟨q'.1, q'.2⟩ : Σ k : ℕ, k.Partition) = ⟨q.1, q.2⟩ ↔ q' = q := by
      cases q'; cases q; rfl
    simp only [hp, hq]
    by_cases hp' : p' = p <;> by_cases hq' : q' = q <;>
      simp only [hp', hq', Prod.mk.injEq, and_true, and_false, ite_true, ite_false,
        mul_one, mul_zero]
  rw [Finset.sum_congr rfl hterm] at h0
  by_cases hmem : (p, q) ∈ (B2.repr (x - y)).support
  · rw [Finset.sum_ite_eq', ite_eq_left hmem] at h0; exact h0
  · exact Finsupp.notMem_support_iff.mp hmem

private lemma biSym_eq_of_jackInner₂_stableJackP_eq {θ : ℝ} (hθ : 0 < θ)
    (x y : SymmetricFunction.BiSym ℝ)
    (hxy : ∀ (a b : ℕ) (α : a.Partition) (β : b.Partition),
      jackInner₂ θ x (SymmetricFunction.stableJackP hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      jackInner₂ θ y (SymmetricFunction.stableJackP hθ α ⊗ₜ[ℝ]
        SymmetricFunction.stableJackP hθ β)) :
    x = y := by
  refine biSym_eq_of_jackInner₂_eq hθ x y fun f g ↦ ?_
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ => rw [TensorProduct.add_tmul, map_add, map_add, ih₁, ih₂]
  | of a f₀ =>
    have hf : (DirectSum.of _ a f₀ : SymmetricFunction ℝ) =
        ∑ α : a.Partition,
          (stableJackPBasis hθ a).repr f₀ α • SymmetricFunction.stableJackP hθ α := by
      conv_lhs => rw [← (stableJackPBasis hθ a).sum_repr f₀, ← DirectSum.lof_eq_of (R := ℝ)]
      simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackPBasis_apply,
        SymmetricFunction.stableJackP_def]
    rw [hf, TensorProduct.sum_tmul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    induction g using DirectSum.induction_on with
    | zero => simp
    | add g₁ g₂ ih₁ ih₂ => rw [TensorProduct.tmul_add, map_add, map_add, ih₁, ih₂]
    | of b g₀ =>
      have hg : (DirectSum.of _ b g₀ : SymmetricFunction ℝ) =
          ∑ β : b.Partition,
            (stableJackPBasis hθ b).repr g₀ β • SymmetricFunction.stableJackP hθ β := by
        conv_lhs => rw [← (stableJackPBasis hθ b).sum_repr g₀, ← DirectSum.lof_eq_of (R := ℝ)]
        simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackPBasis_apply,
          SymmetricFunction.stableJackP_def]
      rw [hg, TensorProduct.tmul_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [TensorProduct.tmul_smul, map_smul, map_smul, hxy a b α β]

private lemma biSym_eq_of_jackInner₂_QP_eq {θ : ℝ} (hθ : 0 < θ)
    (x y : SymmetricFunction.BiSym ℝ)
    (hxy : ∀ (a b : ℕ) (α : a.Partition) (β : b.Partition),
      jackInner₂ θ x (SymmetricFunction.stableJackQ hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      jackInner₂ θ y (SymmetricFunction.stableJackQ hθ α ⊗ₜ[ℝ]
        SymmetricFunction.stableJackP hθ β)) :
    x = y := by
  refine biSym_eq_of_jackInner₂_stableJackP_eq hθ x y fun a b α β ↦ ?_
  have hQ := hxy a b α β
  rw [SymmetricFunction.stableJackQ_eq_inv_smul_stableJackP, ← TensorProduct.smul_tmul',
    map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hQ
  exact mul_left_cancel₀ (inv_ne_zero (stableJackNorm_ne_zero hθ α)) hQ

/-- **Alphabet splitting for $Q_\lambda$**:
$$\Delta(Q_\lambda) = \sum_{m=0}^n \sum_{\mu \vdash m} Q_\mu \otimes Q_{\lambda/\mu}.$$ -/
theorem addXY_stableJackQ {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.addXY ℝ (SymmetricFunction.stableJackQ hθ lam) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        SymmetricFunction.stableJackQ hθ μ ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ lam μ := by
  refine biSym_eq_of_jackInner₂_stableJackP_eq hθ _ _ fun a b α β ↦ ?_
  rw [jackInner₂_addXY θ, map_sum, LinearMap.sum_apply]
  have hterm : ∀ m ∈ Finset.range (n + 1),
      jackInner₂ θ (∑ μ : m.Partition,
          SymmetricFunction.stableJackQ hθ μ ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ lam μ)
        (SymmetricFunction.stableJackP hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      if m = a then
        PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
          (SymmetricFunction.stableJackP hθ α * SymmetricFunction.stableJackP hθ β)
      else 0 := fun m _ ↦ by
    rw [map_sum, LinearMap.sum_apply]
    by_cases hma : m = a
    · subst hma
      rw [ite_eq_left rfl, Finset.sum_eq_single α]
      · rw [jackInner₂_tmul,
          PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ α),
          SymmetricFunction.jackInner_stableJackP_stableJackQ, ite_eq_left rfl, one_mul,
          SymmetricFunction.jackInner_skewJackQ]
      · intro μ _ hμ
        rw [jackInner₂_tmul,
          PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ μ),
          SymmetricFunction.jackInner_stableJackP_stableJackQ,
          ite_eq_right (fun h ↦ hμ (by cases h; rfl)), zero_mul]
      · intro h; exact absurd (mem_univ α) h
    · rw [ite_eq_right hma]
      refine Finset.sum_eq_zero fun μ _ ↦ ?_
      rw [jackInner₂_tmul,
        PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ μ),
        SymmetricFunction.jackInner_stableJackP_stableJackQ,
        ite_eq_right (fun h ↦ hma (congrArg Sigma.fst h).symm), zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with ha
  · rfl
  · have hne : n ≠ a + b := by have := Finset.mem_range.not.mp ha; omega
    have hmul : SymmetricFunction.stableJackP hθ α * SymmetricFunction.stableJackP hθ β =
        DirectSum.of _ (a + b)
          (GradedMonoid.GMul.mul (A := fun k ↦ stableSymmetricSubmodule ℝ k)
            (TauCeti.stableJackP hθ α) (TauCeti.stableJackP hθ β)) := by
      rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def, DirectSum.of_mul_of]
    rw [hmul, SymmetricFunction.stableJackQ_def, PaperLib.SymmetricFunction.jackInner_of_ne θ hne]

/-- **Union specialization of $Q_\lambda$**:
$$Q_\lambda((\rho_1, \rho_2); \theta)
  = \sum_{m=0}^n \sum_{\mu \vdash m} Q_\mu(\rho_1; \theta)\, Q_{\lambda/\mu}(\rho_2; \theta).$$ -/
theorem specUnion_stableJackQ {A : Type*} [CommRing A] [Algebra ℝ A] {θ : ℝ} (hθ : 0 < θ)
    (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] A) {n : ℕ} (lam : n.Partition) :
    PaperLib.SymmetricFunction.specUnion ρ₁ ρ₂ (SymmetricFunction.stableJackQ hθ lam) =
      ∑ m ∈ Finset.range (n + 1), ∑ μ : m.Partition,
        ρ₁ (SymmetricFunction.stableJackQ hθ μ) * ρ₂ (SymmetricFunction.skewJackQ hθ lam μ) := by
  rw [PaperLib.SymmetricFunction.specUnion_def, SymmetricFunction.plethysmAdd_def,
    AlgHom.comp_apply,
    ← SymmetricFunction.addXY_def, addXY_stableJackQ hθ lam]
  simp only [map_sum, Algebra.TensorProduct.productMap_apply_tmul]

/-- **Alphabet splitting for skew Jack functions $Q_{\lambda/\mu}$**:
$$\Delta(Q_{\lambda/\mu})
  = \sum_{k=m}^n \sum_{\nu \vdash k} Q_{\nu/\mu} \otimes Q_{\lambda/\nu}.$$ -/
theorem addXY_skewJackQ {θ : ℝ} (hθ : 0 < θ) {n m : ℕ} (lam : n.Partition) (mu : m.Partition) :
    SymmetricFunction.addXY ℝ (SymmetricFunction.skewJackQ hθ lam mu) =
      ∑ k ∈ Finset.Icc m n, ∑ ν : k.Partition,
        SymmetricFunction.skewJackQ hθ ν mu ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ lam ν := by
  refine biSym_eq_of_jackInner₂_stableJackP_eq hθ _ _ fun a b α β ↦ ?_
  rw [jackInner₂_addXY θ, SymmetricFunction.jackInner_skewJackQ, ← mul_assoc,
    map_sum, LinearMap.sum_apply]
  have hterm : ∀ k ∈ Finset.Icc m n,
      jackInner₂ θ (∑ ν : k.Partition,
          SymmetricFunction.skewJackQ hθ ν mu ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ lam ν)
        (SymmetricFunction.stableJackP hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      if k = m + a then
        PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
          (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ α *
            SymmetricFunction.stableJackP hθ β)
      else 0 := fun k _ ↦ by
    rw [map_sum, LinearMap.sum_apply]
    by_cases hk : k = m + a
    · subst hk
      rw [ite_eq_left rfl]
      have hprod_decomp : SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ α =
          ∑ ν : (m + a).Partition,
            PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ ν)
              (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ α) •
              SymmetricFunction.stableJackP hθ ν := by
        let g : stableSymmetricSubmodule ℝ (m + a) :=
          GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
            (TauCeti.stableJackP hθ mu) (TauCeti.stableJackP hθ α)
        have hmul_eq : SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ α =
            DirectSum.of _ (m + a) g := by
          rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def,
            DirectSum.of_mul_of]
        rw [hmul_eq]
        conv_lhs => rw [← (stableJackPBasis hθ (m + a)).sum_repr g, ← DirectSum.lof_eq_of (R := ℝ)]
        simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackPBasis_apply,
          SymmetricFunction.stableJackP_def]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        rw [stableJackPBasis_repr_eq_stableJackInner, SymmetricFunction.stableJackQ_def,
          PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_comm]
      conv_rhs => rw [hprod_decomp, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun ν _ ↦ ?_
      rw [jackInner₂_tmul, SymmetricFunction.jackInner_skewJackQ,
        SymmetricFunction.jackInner_skewJackQ, Algebra.smul_mul_assoc, map_smul, smul_eq_mul]
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun ν _ ↦ ?_
      rw [jackInner₂_tmul, SymmetricFunction.jackInner_skewJackQ]
      have hmul : SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ α =
          DirectSum.of _ (m + a)
            (GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
              (TauCeti.stableJackP hθ mu) (TauCeti.stableJackP hθ α)) := by
        rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def,
          DirectSum.of_mul_of]
      rw [hmul, SymmetricFunction.stableJackQ_def, PaperLib.SymmetricFunction.jackInner_of_ne θ hk,
        zero_mul]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · rfl
  · have hne : n ≠ m + a + b := by simp only [Finset.mem_Icc] at hmem; omega
    have hmul : SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ α *
          SymmetricFunction.stableJackP hθ β =
        DirectSum.of _ (m + a + b)
          (GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
            (GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
              (TauCeti.stableJackP hθ mu) (TauCeti.stableJackP hθ α))
            (TauCeti.stableJackP hθ β)) := by
      rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def,
        SymmetricFunction.stableJackP_def, DirectSum.of_mul_of, DirectSum.of_mul_of]
    rw [hmul, SymmetricFunction.stableJackQ_def, PaperLib.SymmetricFunction.jackInner_of_ne θ hne]

/-- **Union specialization of skew Jack functions $Q_{\lambda/\mu}$**:
$$Q_{\lambda/\mu}((\rho_1, \rho_2); \theta)
  = \sum_{k=m}^n \sum_{\nu \vdash k}
      Q_{\nu/\mu}(\rho_1; \theta)\, Q_{\lambda/\nu}(\rho_2; \theta).$$ -/
theorem specUnion_skewJackQ {A : Type*} [CommRing A] [Algebra ℝ A] {θ : ℝ} (hθ : 0 < θ)
    (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] A) {n m : ℕ} (lam : n.Partition) (mu : m.Partition) :
    PaperLib.SymmetricFunction.specUnion ρ₁ ρ₂ (SymmetricFunction.skewJackQ hθ lam mu) =
      ∑ k ∈ Finset.Icc m n, ∑ ν : k.Partition,
        ρ₁ (SymmetricFunction.skewJackQ hθ ν mu) * ρ₂ (SymmetricFunction.skewJackQ hθ lam ν) := by
  rw [PaperLib.SymmetricFunction.specUnion_def, SymmetricFunction.plethysmAdd_def,
    AlgHom.comp_apply,
    ← SymmetricFunction.addXY_def, addXY_skewJackQ hθ lam mu]
  simp only [map_sum, Algebra.TensorProduct.productMap_apply_tmul]

private lemma addXY_stableJackQ_swap {θ : ℝ} (hθ : 0 < θ) {n : ℕ} (lam : n.Partition) :
    SymmetricFunction.addXY ℝ (SymmetricFunction.stableJackQ hθ lam) =
      ∑ d ∈ Finset.range (n + 1), ∑ σ : d.Partition,
        SymmetricFunction.skewJackQ hθ lam σ ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ σ := by
  refine biSym_eq_of_jackInner₂_stableJackP_eq hθ _ _ fun a b α β ↦ ?_
  rw [jackInner₂_addXY θ,
    mul_comm (SymmetricFunction.stableJackP hθ α) (SymmetricFunction.stableJackP hθ β),
    map_sum, LinearMap.sum_apply]
  have hterm : ∀ d ∈ Finset.range (n + 1),
      jackInner₂ θ (∑ σ : d.Partition,
          SymmetricFunction.skewJackQ hθ lam σ ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ σ)
        (SymmetricFunction.stableJackP hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      if d = b then
        PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
          (SymmetricFunction.stableJackP hθ β * SymmetricFunction.stableJackP hθ α)
      else 0 := fun d _ ↦ by
    rw [map_sum, LinearMap.sum_apply]
    by_cases hdb : d = b
    · subst hdb
      rw [ite_eq_left rfl, Finset.sum_eq_single β]
      · rw [jackInner₂_tmul,
          PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ β),
          SymmetricFunction.jackInner_stableJackP_stableJackQ, ite_eq_left rfl, mul_one,
          SymmetricFunction.jackInner_skewJackQ]
      · intro σ _ hσ
        rw [jackInner₂_tmul,
          PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ σ),
          SymmetricFunction.jackInner_stableJackP_stableJackQ,
          ite_eq_right (fun h ↦ hσ (by cases h; rfl)), mul_zero]
      · intro h; exact absurd (mem_univ β) h
    · rw [ite_eq_right hdb]
      refine Finset.sum_eq_zero fun σ _ ↦ ?_
      rw [jackInner₂_tmul,
        PaperLib.SymmetricFunction.jackInner_comm θ (SymmetricFunction.stableJackQ hθ σ),
        SymmetricFunction.jackInner_stableJackP_stableJackQ,
        ite_eq_right (fun h ↦ hdb (congrArg Sigma.fst h).symm), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hb
  · rfl
  · have hne : n ≠ b + a := by have := Finset.mem_range.not.mp hb; omega
    have hmul : SymmetricFunction.stableJackP hθ β * SymmetricFunction.stableJackP hθ α =
        DirectSum.of _ (b + a)
          (GradedMonoid.GMul.mul (A := fun k ↦ stableSymmetricSubmodule ℝ k)
            (TauCeti.stableJackP hθ β) (TauCeti.stableJackP hθ α)) := by
      rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def, DirectSum.of_mul_of]
    rw [hmul, SymmetricFunction.stableJackQ_def, PaperLib.SymmetricFunction.jackInner_of_ne θ hne]

private lemma skewJackQ_eq_of_le {θ : ℝ} (hθ : 0 < θ) {n m : ℕ} (hmn : m ≤ n)
    (lam : n.Partition) (mu : m.Partition) :
    ∃ g : stableSymmetricSubmodule ℝ (n - m),
      SymmetricFunction.skewJackQ hθ lam mu = DirectSum.of _ (n - m) g := by
  refine ⟨∑ ν : (n - m).Partition,
      PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ lam)
        (SymmetricFunction.stableJackP hθ mu * SymmetricFunction.stableJackP hθ ν) •
        TauCeti.stableJackQ hθ ν, ?_⟩
  rw [SymmetricFunction.skewJackQ_def, ite_eq_left hmn, ← DirectSum.lof_eq_of (R := ℝ), map_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by
    rw [map_smul, DirectSum.lof_eq_of, ← SymmetricFunction.stableJackQ_def]

private lemma jackInner₂_sum_tmul_mul_sum (θ : ℝ) {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (f₁ f₂ : ι → SymmetricFunction ℝ) (g : κ → SymmetricFunction.BiSym ℝ)
    (u v : SymmetricFunction ℝ) :
    jackInner₂ θ ((∑ i ∈ s, f₁ i ⊗ₜ[ℝ] f₂ i) * ∑ j ∈ t, g j) (u ⊗ₜ[ℝ] v) =
      ∑ i ∈ s, ∑ j ∈ t, jackInner₂ θ ((f₁ i ⊗ₜ[ℝ] f₂ i) * g j) (u ⊗ₜ[ℝ] v) := by
  rw [Finset.sum_mul, map_sum (jackInner₂ θ), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum (jackInner₂ θ), LinearMap.sum_apply]

private lemma jackInner₂_tmul_mul_sum_tmul (θ : ℝ) {κ : Type*} (t : Finset κ)
    (f₁ f₂ : SymmetricFunction ℝ) (g₁ g₂ : κ → SymmetricFunction ℝ)
    (u v : SymmetricFunction ℝ) :
    jackInner₂ θ ((f₁ ⊗ₜ[ℝ] f₂) * ∑ j ∈ t, g₁ j ⊗ₜ[ℝ] g₂ j) (u ⊗ₜ[ℝ] v) =
      ∑ j ∈ t,
        PaperLib.SymmetricFunction.jackInner θ (f₁ * g₁ j) u *
          PaperLib.SymmetricFunction.jackInner θ (f₂ * g₂ j) v := by
  rw [Finset.mul_sum, map_sum (jackInner₂ θ), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul, jackInner₂_tmul]

/-- **Graded algebraic skew Cauchy identity (`eqn:cauchy_skew`)**: for $\theta > 0$,
$\mu \vdash m$, $\rho \vdash r$, and $k \in \mathbb{N}$,
$$\sum_{\lambda \vdash k} P_{\lambda/\mu}(\cdot; \theta) \otimes Q_{\lambda/\rho}(\cdot; \theta)
  = \sum_{s = m + r - k}^{\min(m, r)}
      \Bigl(\sum_{\sigma \vdash k + s - m - r} P_\sigma \otimes Q_\sigma\Bigr)
      \Bigl(\sum_{\tau \vdash s} P_{\rho/\tau} \otimes Q_{\mu/\tau}\Bigr).$$ -/
theorem sum_skewJackP_tmul_skewJackQ {θ : ℝ} (hθ : 0 < θ) {m r : ℕ}
    (mu : m.Partition) (rho : r.Partition) (k : ℕ) :
    ∑ lam : k.Partition,
        SymmetricFunction.skewJackP hθ lam mu ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ lam rho =
      ∑ s ∈ Finset.Icc (m + r - k) (min m r),
        (∑ σ : (k + s - (m + r)).Partition,
          SymmetricFunction.stableJackP hθ σ ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ σ) *
        (∑ τ : s.Partition,
          SymmetricFunction.skewJackP hθ rho τ ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ mu τ) := by
  refine biSym_eq_of_jackInner₂_QP_eq hθ _ _ fun a b α β ↦ ?_
  have hLHS : jackInner₂ θ
      (∑ lam : k.Partition,
        SymmetricFunction.skewJackP hθ lam mu ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ lam rho)
      (SymmetricFunction.stableJackQ hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      if k = m + a ∧ k = r + b then
        PaperLib.SymmetricFunction.jackInner θ
          (SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ α)
          (SymmetricFunction.stableJackP hθ rho * SymmetricFunction.stableJackP hθ β)
      else 0 := by
    rw [map_sum, LinearMap.sum_apply]
    by_cases hdeg : k = m + a ∧ k = r + b
    · rw [ite_eq_left hdeg]
      rcases hdeg with ⟨hkma, hkrb⟩
      subst hkma
      let qProd : stableSymmetricSubmodule ℝ (m + a) :=
        GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
          (TauCeti.stableJackQ hθ mu) (TauCeti.stableJackQ hθ α)
      have hq_eq : SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ α =
          DirectSum.of _ (m + a) qProd := by
        rw [SymmetricFunction.stableJackQ_def, SymmetricFunction.stableJackQ_def,
          DirectSum.of_mul_of]
      have hq_decomp : SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ α =
          ∑ lam : (m + a).Partition,
            PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ lam)
              (SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ α) •
              SymmetricFunction.stableJackQ hθ lam := by
        rw [hq_eq]
        conv_lhs =>
          rw [← (stableJackQBasis hθ (m + a)).sum_repr qProd, ← DirectSum.lof_eq_of (R := ℝ)]
        simp only [map_sum, map_smul, DirectSum.lof_eq_of, stableJackQBasis_apply,
          SymmetricFunction.stableJackQ_def]
        refine Finset.sum_congr rfl fun lam _ ↦ ?_
        rw [stableJackQBasis_repr_eq_stableJackInner, SymmetricFunction.stableJackP_def,
          PaperLib.SymmetricFunction.jackInner_of_same, stableJackInner_comm]
      conv_rhs => rw [hq_decomp, map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun lam _ ↦ ?_
      rw [jackInner₂_tmul, SymmetricFunction.jackInner_skewJackP,
        SymmetricFunction.jackInner_skewJackQ, map_smul, LinearMap.smul_apply, smul_eq_mul]
    · rw [ite_eq_right hdeg]
      refine Finset.sum_eq_zero fun lam _ ↦ ?_
      rw [jackInner₂_tmul, SymmetricFunction.jackInner_skewJackP,
        SymmetricFunction.jackInner_skewJackQ]
      by_cases hkma : k = m + a
      · have hkrb : k ≠ r + b := fun h ↦ hdeg ⟨hkma, h⟩
        have hp_eq : SymmetricFunction.stableJackP hθ rho * SymmetricFunction.stableJackP hθ β =
            DirectSum.of _ (r + b)
              (GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
                (TauCeti.stableJackP hθ rho) (TauCeti.stableJackP hθ β)) := by
          rw [SymmetricFunction.stableJackP_def, SymmetricFunction.stableJackP_def,
            DirectSum.of_mul_of]
        rw [hp_eq, SymmetricFunction.stableJackQ_def hθ lam,
          PaperLib.SymmetricFunction.jackInner_of_ne θ hkrb, mul_zero]
      · have hq_eq : SymmetricFunction.stableJackQ hθ mu * SymmetricFunction.stableJackQ hθ α =
            DirectSum.of _ (m + a)
              (GradedMonoid.GMul.mul (A := fun d ↦ stableSymmetricSubmodule ℝ d)
                (TauCeti.stableJackQ hθ mu) (TauCeti.stableJackQ hθ α)) := by
          rw [SymmetricFunction.stableJackQ_def, SymmetricFunction.stableJackQ_def,
            DirectSum.of_mul_of]
        rw [hq_eq, SymmetricFunction.stableJackP_def hθ lam,
          PaperLib.SymmetricFunction.jackInner_of_ne θ hkma, zero_mul]
  rw [hLHS]
  have hRHS_term : ∀ s ∈ Finset.Icc (m + r - k) (min m r),
      jackInner₂ θ
        ((∑ σ : (k + s - (m + r)).Partition,
            SymmetricFunction.stableJackP hθ σ ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ σ) *
          (∑ τ : s.Partition,
            SymmetricFunction.skewJackP hθ rho τ ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ mu τ))
        (SymmetricFunction.stableJackQ hθ α ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
      if k = m + a ∧ k = r + b then
        ∑ σ : (k + s - (m + r)).Partition, ∑ τ : s.Partition,
          PaperLib.SymmetricFunction.jackInner θ
            (SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ)
            (SymmetricFunction.stableJackP hθ rho) *
          PaperLib.SymmetricFunction.jackInner θ
            (SymmetricFunction.skewJackQ hθ mu τ * SymmetricFunction.stableJackQ hθ σ)
            (SymmetricFunction.stableJackP hθ β)
      else 0 := by
    intro s hs
    have hs_mem := Finset.mem_Icc.mp hs
    have hsm : s ≤ m := le_trans hs_mem.2 (min_le_left m r)
    have hsr : s ≤ r := le_trans hs_mem.2 (min_le_right m r)
    rw [jackInner₂_sum_tmul_mul_sum θ]
    simp_rw [Algebra.TensorProduct.tmul_mul_tmul, jackInner₂_tmul]
    have hswap1 : ∀ (σ : (k + s - (m + r)).Partition) (τ : s.Partition),
        PaperLib.SymmetricFunction.jackInner θ
          (SymmetricFunction.stableJackP hθ σ * SymmetricFunction.skewJackP hθ rho τ)
          (SymmetricFunction.stableJackQ hθ α) *
        PaperLib.SymmetricFunction.jackInner θ
          (SymmetricFunction.stableJackQ hθ σ * SymmetricFunction.skewJackQ hθ mu τ)
          (SymmetricFunction.stableJackP hθ β) =
        PaperLib.SymmetricFunction.jackInner θ
          (SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ)
          (SymmetricFunction.stableJackP hθ rho) *
        PaperLib.SymmetricFunction.jackInner θ
          (SymmetricFunction.skewJackQ hθ mu τ * SymmetricFunction.stableJackQ hθ σ)
          (SymmetricFunction.stableJackP hθ β) := fun σ τ ↦ by
      congr 1
      · calc PaperLib.SymmetricFunction.jackInner θ
              (SymmetricFunction.stableJackP hθ σ * SymmetricFunction.skewJackP hθ rho τ)
              (SymmetricFunction.stableJackQ hθ α)
            = PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackQ hθ α)
                (SymmetricFunction.stableJackP hθ σ * SymmetricFunction.skewJackP hθ rho τ) :=
                PaperLib.SymmetricFunction.jackInner_comm θ _ _
          _ = PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.skewJackQ hθ α σ)
                (SymmetricFunction.skewJackP hθ rho τ) :=
                (SymmetricFunction.jackInner_skewJackQ hθ α σ _).symm
          _ = PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.skewJackP hθ rho τ)
                (SymmetricFunction.skewJackQ hθ α σ) :=
                PaperLib.SymmetricFunction.jackInner_comm θ _ _
          _ = PaperLib.SymmetricFunction.jackInner θ (SymmetricFunction.stableJackP hθ rho)
                (SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ) :=
                SymmetricFunction.jackInner_skewJackP hθ rho τ _
          _ = PaperLib.SymmetricFunction.jackInner θ
                (SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ)
                (SymmetricFunction.stableJackP hθ rho) :=
                PaperLib.SymmetricFunction.jackInner_comm θ _ _
      · rw [mul_comm]
    simp_rw [hswap1]
    split_ifs with hdeg
    · rfl
    · refine Finset.sum_eq_zero fun σ _ ↦ Finset.sum_eq_zero fun τ _ ↦ ?_
      let d := k + s - (m + r)
      by_cases had : a < d
      · rw [SymmetricFunction.skewJackQ_eq_zero_of_lt hθ had α σ, mul_zero, map_zero,
          LinearMap.zero_apply, zero_mul]
      · push Not at had
        by_cases hkma : k = m + a
        · have hkrb : k ≠ r + b := fun h ↦ hdeg ⟨hkma, h⟩
          obtain ⟨g, hg⟩ := skewJackQ_eq_of_le hθ hsm mu τ
          have hprod2 : SymmetricFunction.skewJackQ hθ mu τ * SymmetricFunction.stableJackQ hθ σ =
              DirectSum.of _ (m - s + d)
                (GradedMonoid.GMul.mul (A := fun idx ↦ stableSymmetricSubmodule ℝ idx)
                  g (TauCeti.stableJackQ hθ σ)) := by
            rw [hg, SymmetricFunction.stableJackQ_def, DirectSum.of_mul_of]
          rw [hprod2, SymmetricFunction.stableJackP_def hθ β,
            PaperLib.SymmetricFunction.jackInner_of_ne θ (by omega), mul_zero]
        · obtain ⟨g, hg⟩ := skewJackQ_eq_of_le hθ had α σ
          have hprod1 : SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ =
              DirectSum.of _ (s + (a - d))
                (GradedMonoid.GMul.mul (A := fun idx ↦ stableSymmetricSubmodule ℝ idx)
                  (TauCeti.stableJackQ hθ τ) g) := by
            rw [SymmetricFunction.stableJackQ_def, hg, DirectSum.of_mul_of]
          rw [hprod1, SymmetricFunction.stableJackP_def hθ rho,
            PaperLib.SymmetricFunction.jackInner_of_ne θ (by omega), zero_mul]
  rw [map_sum (jackInner₂ θ), LinearMap.sum_apply, Finset.sum_congr rfl hRHS_term]
  by_cases hdeg : k = m + a ∧ k = r + b
  · simp only [ite_eq_left hdeg]
    rcases hdeg with ⟨hkma, hkrb⟩
    rw [← jackInner₂_addXY θ, map_mul, addXY_stableJackQ hθ mu, addXY_stableJackQ_swap hθ α,
      Finset.sum_mul, map_sum (jackInner₂ θ), LinearMap.sum_apply]
    have hcollapse : ∀ s ∈ Finset.range (m + 1),
        jackInner₂ θ
          ((∑ τ : s.Partition,
              SymmetricFunction.stableJackQ hθ τ ⊗ₜ[ℝ] SymmetricFunction.skewJackQ hθ mu τ) *
            ∑ d ∈ Finset.range (a + 1), ∑ σ : d.Partition,
              SymmetricFunction.skewJackQ hθ α σ ⊗ₜ[ℝ] SymmetricFunction.stableJackQ hθ σ)
          (SymmetricFunction.stableJackP hθ rho ⊗ₜ[ℝ] SymmetricFunction.stableJackP hθ β) =
        if s ∈ Finset.Icc (m + r - k) (min m r) then
          ∑ σ : (k + s - (m + r)).Partition, ∑ τ : s.Partition,
            PaperLib.SymmetricFunction.jackInner θ
              (SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ)
              (SymmetricFunction.stableJackP hθ rho) *
            PaperLib.SymmetricFunction.jackInner θ
              (SymmetricFunction.skewJackQ hθ mu τ * SymmetricFunction.stableJackQ hθ σ)
              (SymmetricFunction.stableJackP hθ β)
        else 0 := by
      intro s hs_range
      rw [jackInner₂_sum_tmul_mul_sum θ]
      simp_rw [jackInner₂_tmul_mul_sum_tmul θ]
      have hsm : s ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs_range)
      have hzero_d : ∀ (τ : s.Partition) (d : ℕ), d ≤ a → s + (a - d) ≠ r →
          ∑ σ : d.Partition,
            PaperLib.SymmetricFunction.jackInner θ
              (SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ)
              (SymmetricFunction.stableJackP hθ rho) *
            PaperLib.SymmetricFunction.jackInner θ
              (SymmetricFunction.skewJackQ hθ mu τ * SymmetricFunction.stableJackQ hθ σ)
              (SymmetricFunction.stableJackP hθ β) = 0 := fun τ d hda hne_r ↦
        Finset.sum_eq_zero fun σ _ ↦ by
          obtain ⟨g, hg⟩ := skewJackQ_eq_of_le hθ hda α σ
          have hprod1 : SymmetricFunction.stableJackQ hθ τ * SymmetricFunction.skewJackQ hθ α σ =
              DirectSum.of _ (s + (a - d))
                (GradedMonoid.GMul.mul (A := fun idx ↦ stableSymmetricSubmodule ℝ idx)
                  (TauCeti.stableJackQ hθ τ) g) := by
            rw [SymmetricFunction.stableJackQ_def, hg, DirectSum.of_mul_of]
          rw [hprod1, SymmetricFunction.stableJackP_def hθ rho,
            PaperLib.SymmetricFunction.jackInner_of_ne θ hne_r, zero_mul]
      by_cases hs_icc : s ∈ Finset.Icc (m + r - k) (min m r)
      · rw [ite_eq_left hs_icc]
        have hs_mem : m + r - k ≤ s ∧ (s ≤ m ∧ s ≤ r) := by
          simpa only [Finset.mem_Icc, le_min_iff] using hs_icc
        have hd₀_mem : k + s - (m + r) ∈ Finset.range (a + 1) := Finset.mem_range.mpr (by omega)
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ ↦ Finset.sum_eq_single_of_mem (k + s - (m + r)) hd₀_mem
          fun d hd_range hd_ne ↦ by
            have hda : d ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_range)
            exact hzero_d τ d hda (by omega)
      · rw [ite_eq_right hs_icc]
        refine Finset.sum_eq_zero fun τ _ ↦ Finset.sum_eq_zero fun d hd_range ↦
          hzero_d τ d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd_range))
            (by simp only [Finset.mem_Icc, le_min_iff] at hs_icc; omega)
    rw [Finset.sum_congr rfl hcollapse, ← Finset.sum_filter]
    have hfilt : (Finset.range (m + 1)).filter (fun s ↦ s ∈ Finset.Icc (m + r - k) (min m r)) =
        Finset.Icc (m + r - k) (min m r) := by
      ext s; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc, le_min_iff]; omega
    rw [hfilt]
  · simp only [ite_eq_right hdeg, Finset.sum_const_zero]

/-- **Specialized graded skew Cauchy identity (`eqn:cauchy_skew`)**. -/
theorem sum_spec_skewJackP_mul_skewJackQ {A : Type*} [CommRing A] [Algebra ℝ A] {θ : ℝ}
    (hθ : 0 < θ) (ρ₁ ρ₂ : SymmetricFunction ℝ →ₐ[ℝ] A) {m r : ℕ}
    (mu : m.Partition) (rho : r.Partition) (k : ℕ) :
    ∑ lam : k.Partition,
        ρ₁ (SymmetricFunction.skewJackP hθ lam mu) * ρ₂ (SymmetricFunction.skewJackQ hθ lam rho) =
      ∑ s ∈ Finset.Icc (m + r - k) (min m r),
        (∑ σ : (k + s - (m + r)).Partition,
          ρ₁ (SymmetricFunction.stableJackP hθ σ) * ρ₂ (SymmetricFunction.stableJackQ hθ σ)) *
        (∑ τ : s.Partition,
          ρ₁ (SymmetricFunction.skewJackP hθ rho τ) *
            ρ₂ (SymmetricFunction.skewJackQ hθ mu τ)) := by
  have h := congrArg (Algebra.TensorProduct.productMap ρ₁ ρ₂)
    (sum_skewJackP_tmul_skewJackQ hθ mu rho k)
  simpa only [map_sum, map_mul, Algebra.TensorProduct.productMap_apply_tmul] using h

end AlphabetSplitting

end TauCeti
