module

public import PaperLib.InformationTheory.ChannelCapacity.CMACConfidential

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information Densities and Concentration for the CMAC-CM

Effective destination and eavesdropper channels, conditional and output marginal probability mass
functions, single-letter information densities in nats and their variances, exact single-letter
mutual-information and conditional-mutual-information expectation identities, $n$-letter block
joint laws, likelihood-ratio threshold sets, Chebyshev lower-tail concentration bounds, and
change-of-measure collision bounds for the discrete memoryless Cognitive Multiple-Access Channel
with Confidential Messages (CMAC-CM), all proved under standard Lean axioms.

## Main definitions

- `PaperLib.InformationTheory.cmacEffDestChannel`,
  `PaperLib.InformationTheory.cmacEffEavesChannel`,
  `PaperLib.InformationTheory.cmacCondDestPMF`,
  `PaperLib.InformationTheory.cmacDestOutputPMF`,
  `PaperLib.InformationTheory.cmacCondEavesPMF`,
  `PaperLib.InformationTheory.cmacReducedDestJointPMF`,
  `PaperLib.InformationTheory.cmacReducedEavesJointPMF`.
- `PaperLib.InformationTheory.cmacDestCondInfoDensity`,
  `PaperLib.InformationTheory.cmacDestJointInfoDensity`,
  `PaperLib.InformationTheory.cmacEavesCondInfoDensity`,
  `PaperLib.InformationTheory.cmacDestCondInfoVariance`,
  `PaperLib.InformationTheory.cmacDestJointInfoVariance`,
  `PaperLib.InformationTheory.cmacEavesCondInfoVariance`.
- `PaperLib.InformationTheory.cmacBlockDestJointPMF`,
  `PaperLib.InformationTheory.cmacDestCondThresholdSet`,
  `PaperLib.InformationTheory.cmacDestJointThresholdSet`.

## Main results

- Block channel factorization and marginal identities:
  `PaperLib.InformationTheory.pi_pX₁_bind_dest`,
  `PaperLib.InformationTheory.pi_pX₁_bind_eaves`,
  `PaperLib.InformationTheory.sum_pi_cmacEffDestChannel_eq`,
  `PaperLib.InformationTheory.sum_pi_cmacCondDestPMF_eq`.
- Single-letter expectation identities:
  `PaperLib.InformationTheory.sum_cmacDestCondInfoDensity_eq`,
  `PaperLib.InformationTheory.sum_cmacDestJointInfoDensity_eq`,
  `PaperLib.InformationTheory.sum_cmacEavesCondInfoDensity_eq`.
- Concentration and collision bounds:
  `PaperLib.InformationTheory.chebyshev_not_cmacDestCondThresholdSet`,
  `PaperLib.InformationTheory.chebyshev_not_cmacDestJointThresholdSet`,
  `PaperLib.InformationTheory.cmacDestCondThresholdSet_prob_le`,
  `PaperLib.InformationTheory.cmacDestJointThresholdSet_prob_le`.

## References

- Y. Liang and H. V. Poor, *"Multiple-Access Channels With Confidential Messages"*,
  *IEEE Trans. Inf. Theory* 54(3), 976–1002, 2008, DOI: 10.1109/TIT.2007.915706.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley, 2006.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set _root_.InformationTheory

namespace PaperLib.InformationTheory

/-! ### Private PMF and Product-Measure Helpers -/

private lemma pmf_bind_const {α β : Type*} (p : PMF α) (q : PMF β) :
    p.bind (fun _ ↦ q) = q := by
  ext y; rw [PMF.bind_apply, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

private def prodArrowEquiv (n : ℕ) (Y Y₂ : Type*) :
    ((Fin n → Y) × (Fin n → Y₂)) ≃ (Fin n → Y × Y₂) where
  toFun p i := (p.1 i, p.2 i)
  invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := rfl
  right_inv _ := rfl

private lemma pmf_pi_map_fst {Y Y₂ : Type*} [Finite Y₂] {n : ℕ}
    (q : Fin n → PMF (Y × Y₂)) :
    (PMF.pi q).map (fun yy₂ i ↦ (yy₂ i).1) = PMF.pi fun i ↦ (q i).map Prod.fst := by
  classical
  have := Fintype.ofFinite Y₂
  ext y
  rw [PMF.map_apply, PMF.pi_apply, ← (prodArrowEquiv n Y Y₂).tsum_eq]
  calc _ = ∑' p : (Fin n → Y) × (Fin n → Y₂),
        if y = p.1 then ∏ i : Fin n, q i (p.1 i, p.2 i) else 0 :=
      tsum_congr fun p ↦ by
        by_cases h : y = p.1
        · simp [h, PMF.pi_apply, prodArrowEquiv]
        · have h1 : ¬ y = fun i ↦ (prodArrowEquiv n Y Y₂ p i).1 := h
          simp [h, h1]
    _ = ∏ i : Fin n, (q i).map Prod.fst (y i) := by
      rw [tsum_prod', tsum_eq_single y]
      · simp only [↓reduceIte, tsum_fintype]
        rw [← Fintype.prod_sum fun (i : Fin n) (b : Y₂) ↦ q i (y i, b)]
        exact Finset.prod_congr rfl fun i _ ↦ (PMF.map_fst_apply_fintype (q i) (y i)).symm
      · intro y' hy'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hy'.symm]

private lemma pmf_pi_map_snd {Y Y₂ : Type*} [Finite Y] {n : ℕ}
    (q : Fin n → PMF (Y × Y₂)) :
    (PMF.pi q).map (fun yy₂ i ↦ (yy₂ i).2) = PMF.pi fun i ↦ (q i).map Prod.snd := by
  classical
  have := Fintype.ofFinite Y
  ext y₂
  rw [PMF.map_apply, PMF.pi_apply, ← (prodArrowEquiv n Y Y₂).tsum_eq]
  calc _ = ∑' p : (Fin n → Y) × (Fin n → Y₂),
        if y₂ = p.2 then ∏ i : Fin n, q i (p.1 i, p.2 i) else 0 :=
      tsum_congr fun p ↦ by
        by_cases h : y₂ = p.2
        · simp [h, PMF.pi_apply, prodArrowEquiv]
        · have h1 : ¬ y₂ = fun i ↦ (prodArrowEquiv n Y Y₂ p i).2 := h
          simp [h, h1]
    _ = ∏ i : Fin n, (q i).map Prod.snd (y₂ i) := by
      rw [tsum_prod', tsum_comm, tsum_eq_single y₂]
      · simp only [↓reduceIte, tsum_fintype]
        rw [← Fintype.prod_sum fun (i : Fin n) (a : Y) ↦ q i (a, y₂ i)]
        exact Finset.prod_congr rfl fun i _ ↦ (PMF.map_snd_apply_fintype (q i) (y₂ i)).symm
      · intro y₂' hy₂'; exact tsum_eq_zero_iff.mpr fun _ ↦ by simp [hy₂'.symm]

private lemma pmf_pi_bind_pi {X Y : Type*} [Finite X] {n : ℕ}
    (p : Fin n → PMF X) (K : Fin n → X → PMF Y) :
    (PMF.pi p).bind (fun x ↦ PMF.pi fun i ↦ K i (x i)) =
      PMF.pi fun i ↦ (p i).bind (K i) := by
  have := Fintype.ofFinite X
  ext y
  rw [PMF.bind_apply, tsum_fintype, PMF.pi_apply]
  have hprod : ∀ x : Fin n → X,
      PMF.pi p x * PMF.pi (fun i ↦ K i (x i)) y = ∏ i : Fin n, p i (x i) * K i (x i) (y i) :=
    fun x ↦ by rw [PMF.pi_apply, PMF.pi_apply, Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (a : X) ↦ p i a * K i a (y i)]
  exact Finset.prod_congr rfl fun i _ ↦ by rw [PMF.bind_apply, tsum_fintype]

private lemma sum_pi_toReal_mul_pi {X Y : Type*} [Fintype X] {n : ℕ}
    (p : Fin n → PMF X) (K : Fin n → X → PMF Y) (y : Fin n → Y) :
    (∑ x : Fin n → X, (PMF.pi p x).toReal * (PMF.pi (fun i ↦ K i (x i)) y).toReal) =
      (PMF.pi (fun i ↦ (p i).bind (K i)) y).toReal := by
  have hprod : ∀ x : Fin n → X,
      (PMF.pi p x).toReal * (PMF.pi (fun i ↦ K i (x i)) y).toReal =
        ∏ i : Fin n, (p i (x i)).toReal * (K i (x i) (y i)).toReal := fun x ↦ by
    rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
      Finset.prod_mul_distrib]
  simp_rw [hprod]
  rw [← Fintype.prod_sum fun (i : Fin n) (a : X) ↦ (p i a).toReal * (K i a (y i)).toReal,
    PMF.pi_apply, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top ((p i).apply_ne_top a) ((K i a).apply_ne_top _)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul.symm

/-! ### Section 1: Effective Channels and Single-Letter Marginals -/

section EffectiveChannels

variable {Q U X₁ X₂ Y Y₂ : Type*}

/-- Effective destination channel `W_Y(y | u, x₂)` obtained by composing `p_{X₁ | U}` with
the CMAC-CM kernel `W` and marginalizing out `Y₂`. -/
def cmacEffDestChannel (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (ux₂ : U × X₂) : PMF Y :=
  ((pX₁ ux₂.1).bind fun x₁ ↦ W (x₁, ux₂.2)).map Prod.fst

/-- Real-valued finite-sum formula for `cmacEffDestChannel`. -/
theorem toReal_cmacEffDestChannel [Fintype X₁] [Fintype Y₂]
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (u : U) (x₂ : X₂) (y : Y) :
    (cmacEffDestChannel pX₁ W (u, x₂) y).toReal =
      ∑ x₁ : X₁, (pX₁ u x₁).toReal * ∑ y₂ : Y₂, (W (x₁, x₂) (y, y₂)).toReal := by
  change ((((pX₁ u).bind fun x₁ ↦ W (x₁, x₂)).map Prod.fst) y).toReal = _
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x₁ _ ↦
      ENNReal.mul_ne_top ((pX₁ u).apply_ne_top x₁) (((W (x₁, x₂)).map Prod.fst).apply_ne_top y)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.map_fst_apply_fintype,
    ENNReal.toReal_sum fun y₂ _ ↦ (W (x₁, x₂)).apply_ne_top (y, y₂)]

/-- Block channel factorization for the effective destination channel under `PMF.pi (pX₁ ∘ u)`. -/
theorem pi_pX₁_bind_dest [Finite X₁] [Finite Y₂] (n : ℕ)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (u : Fin n → U) (x₂ : Fin n → X₂) :
    (PMF.pi fun i ↦ pX₁ (u i)).bind
        (fun x₁ ↦ (PMF.pi fun i ↦ W (x₁ i, x₂ i)).map fun yy₂ i ↦ (yy₂ i).1) =
      PMF.pi fun i ↦ cmacEffDestChannel pX₁ W (u i, x₂ i) := by
  have hinner : (fun x₁ : Fin n → X₁ ↦
      (PMF.pi fun i ↦ W (x₁ i, x₂ i)).map fun yy₂ i ↦ (yy₂ i).1) =
      (fun x₁ : Fin n → X₁ ↦ PMF.pi fun i ↦ (W (x₁ i, x₂ i)).map Prod.fst) :=
    funext fun x₁ ↦ pmf_pi_map_fst (fun i ↦ W (x₁ i, x₂ i))
  rw [hinner,
    pmf_pi_bind_pi (fun i ↦ pX₁ (u i)) (fun i x₁ ↦ (W (x₁, x₂ i)).map Prod.fst)]
  congr 1; funext i; exact (PMF.map_bind _ _ _).symm

/-- Effective eavesdropper channel `W_{Y₂}(y₂ | u, x₂)` obtained by composing `p_{X₁ | U}` with
the CMAC-CM kernel `W` and marginalizing out `Y`. -/
def cmacEffEavesChannel (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (ux₂ : U × X₂) : PMF Y₂ :=
  ((pX₁ ux₂.1).bind fun x₁ ↦ W (x₁, ux₂.2)).map Prod.snd

/-- Real-valued finite-sum formula for `cmacEffEavesChannel`. -/
theorem toReal_cmacEffEavesChannel [Fintype X₁] [Fintype Y]
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (u : U) (x₂ : X₂) (y₂ : Y₂) :
    (cmacEffEavesChannel pX₁ W (u, x₂) y₂).toReal =
      ∑ x₁ : X₁, (pX₁ u x₁).toReal * ∑ y : Y, (W (x₁, x₂) (y, y₂)).toReal := by
  change ((((pX₁ u).bind fun x₁ ↦ W (x₁, x₂)).map Prod.snd) y₂).toReal = _
  rw [PMF.map_bind, PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x₁ _ ↦
      ENNReal.mul_ne_top ((pX₁ u).apply_ne_top x₁) (((W (x₁, x₂)).map Prod.snd).apply_ne_top y₂)]
  refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [ENNReal.toReal_mul, PMF.map_snd_apply_fintype,
    ENNReal.toReal_sum fun y _ ↦ (W (x₁, x₂)).apply_ne_top (y, y₂)]

/-- Block channel factorization for the effective eavesdropper channel under `PMF.pi (pX₁ ∘ u)`. -/
theorem pi_pX₁_bind_eaves [Finite X₁] [Finite Y] (n : ℕ)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (u : Fin n → U) (x₂ : Fin n → X₂) :
    (PMF.pi fun i ↦ pX₁ (u i)).bind
        (fun x₁ ↦ (PMF.pi fun i ↦ W (x₁ i, x₂ i)).map fun yy₂ i ↦ (yy₂ i).2) =
      PMF.pi fun i ↦ cmacEffEavesChannel pX₁ W (u i, x₂ i) := by
  have hinner : (fun x₁ : Fin n → X₁ ↦
      (PMF.pi fun i ↦ W (x₁ i, x₂ i)).map fun yy₂ i ↦ (yy₂ i).2) =
      (fun x₁ : Fin n → X₁ ↦ PMF.pi fun i ↦ (W (x₁ i, x₂ i)).map Prod.snd) :=
    funext fun x₁ ↦ pmf_pi_map_snd (fun i ↦ W (x₁ i, x₂ i))
  rw [hinner,
    pmf_pi_bind_pi (fun i ↦ pX₁ (u i)) (fun i x₁ ↦ (W (x₁, x₂ i)).map Prod.snd)]
  congr 1; funext i; exact (PMF.map_bind _ _ _).symm

/-- Conditional destination output distribution `p_{Y | Q, X₂}(y | q, x₂)`. -/
def cmacCondDestPMF (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (qx₂ : Q × X₂) : PMF Y :=
  (pU qx₂.1).bind fun u ↦ cmacEffDestChannel pX₁ W (u, qx₂.2)

/-- Real-valued finite-sum formula for `cmacCondDestPMF`. -/
theorem toReal_cmacCondDestPMF [Fintype U]
    (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qx₂ : Q × X₂) (y : Y) :
    (cmacCondDestPMF pU pX₁ W qx₂ y).toReal =
      ∑ u : U, (pU qx₂.1 u).toReal * (cmacEffDestChannel pX₁ W (u, qx₂.2) y).toReal := by
  change (((pU qx₂.1).bind fun u ↦ cmacEffDestChannel pX₁ W (u, qx₂.2)) y).toReal = _
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦
      ENNReal.mul_ne_top ((pU qx₂.1).apply_ne_top u) ((cmacEffDestChannel _ _ _).apply_ne_top y)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Block conditional destination marginal identity summing out `u : Fin n → U`. -/
theorem sum_pi_cmacEffDestChannel_eq [Fintype U] (n : ℕ)
    (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qx₂ : Fin n → Q × X₂) (y : Fin n → Y) :
    (∑ u : Fin n → U,
      (PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal *
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u i, (qx₂ i).2)) y).toReal) =
      (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx₂ i)) y).toReal :=
  sum_pi_toReal_mul_pi (fun i ↦ pU (qx₂ i).1)
    (fun i u ↦ cmacEffDestChannel pX₁ W (u, (qx₂ i).2)) y

/-- Marginal destination output distribution `p_Y(y)`. -/
def cmacDestOutputPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) : PMF Y :=
  pQX₂.bind (cmacCondDestPMF pU pX₁ W)

/-- Real-valued finite-sum formula for `cmacDestOutputPMF`. -/
theorem toReal_cmacDestOutputPMF [Fintype Q] [Fintype X₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (y : Y) :
    (cmacDestOutputPMF pQX₂ pU pX₁ W y).toReal =
      ∑ qx₂ : Q × X₂, (pQX₂ qx₂).toReal * (cmacCondDestPMF pU pX₁ W qx₂ y).toReal := by
  change ((pQX₂.bind (cmacCondDestPMF pU pX₁ W)) y).toReal = _
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun qx₂ _ ↦
      ENNReal.mul_ne_top (pQX₂.apply_ne_top qx₂) ((cmacCondDestPMF _ _ _ _).apply_ne_top y)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Block marginal destination output identity summing out `qx₂ : Fin n → Q × X₂`. -/
theorem sum_pi_cmacCondDestPMF_eq [Fintype Q] [Fintype X₂] (n : ℕ)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (y : Fin n → Y) :
    (∑ qx₂ : Fin n → Q × X₂,
      (PMF.pi (fun _ : Fin n ↦ pQX₂) qx₂).toReal *
        (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx₂ i)) y).toReal) =
      (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) y).toReal :=
  sum_pi_toReal_mul_pi (fun _ ↦ pQX₂) (fun _ ↦ cmacCondDestPMF pU pX₁ W) y

/-- Conditional eavesdropper output distribution `p_{Y₂ | Q, X₂}(y₂ | q, x₂)`. -/
def cmacCondEavesPMF (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (qx₂ : Q × X₂) : PMF Y₂ :=
  (pU qx₂.1).bind fun u ↦ cmacEffEavesChannel pX₁ W (u, qx₂.2)

/-- Real-valued finite-sum formula for `cmacCondEavesPMF`. -/
theorem toReal_cmacCondEavesPMF [Fintype U]
    (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qx₂ : Q × X₂) (y₂ : Y₂) :
    (cmacCondEavesPMF pU pX₁ W qx₂ y₂).toReal =
      ∑ u : U, (pU qx₂.1 u).toReal * (cmacEffEavesChannel pX₁ W (u, qx₂.2) y₂).toReal := by
  change (((pU qx₂.1).bind fun u ↦ cmacEffEavesChannel pX₁ W (u, qx₂.2)) y₂).toReal = _
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun u _ ↦
      ENNReal.mul_ne_top ((pU qx₂.1).apply_ne_top u) ((cmacEffEavesChannel _ _ _).apply_ne_top y₂)]
  exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul

/-- Block conditional eavesdropper marginal identity summing out `u : Fin n → U`. -/
theorem sum_pi_cmacEffEavesChannel_eq [Fintype U] (n : ℕ)
    (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qx₂ : Fin n → Q × X₂) (y₂ : Fin n → Y₂) :
    (∑ u : Fin n → U,
      (PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal *
        (PMF.pi (fun i ↦ cmacEffEavesChannel pX₁ W (u i, (qx₂ i).2)) y₂).toReal) =
      (PMF.pi (fun i ↦ cmacCondEavesPMF pU pX₁ W (qx₂ i)) y₂).toReal :=
  sum_pi_toReal_mul_pi (fun i ↦ pU (qx₂ i).1)
    (fun i u ↦ cmacEffEavesChannel pX₁ W (u, (qx₂ i).2)) y₂

private def reducedJointPMF {Z : Type*} (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (K : U × X₂ → PMF Z) : PMF ((Q × X₂) × U × Z) :=
  pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ (K (u, qx₂.2)).map fun y ↦ (qx₂, u, y)

private lemma reducedJointPMF_apply {Z : Type*} (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (K : U × X₂ → PMF Z) (z : (Q × X₂) × U × Z) :
    reducedJointPMF pQX₂ pU K z = pQX₂ z.1 * pU z.1.1 z.2.1 * K (z.2.1, z.1.2) z.2.2 := by
  classical
  rcases z with ⟨qx₂, u, y⟩
  change (pQX₂.bind fun qx₂' ↦ (pU qx₂'.1).bind fun u' ↦
    (K (u', qx₂'.2)).map fun y' ↦ (qx₂', u', y')) (qx₂, u, y) = _
  rw [PMF.bind_apply, tsum_eq_single qx₂]
  · rw [PMF.bind_apply, tsum_eq_single u]
    · rw [PMF.map_apply, tsum_eq_single y]
      · simp [mul_assoc]
      · intro y' hy'; simp [hy'.symm]
    · intro u' hu'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hu'.symm], mul_zero]
  · intro qx₂' hqx₂'
    rw [PMF.bind_apply, tsum_eq_zero_iff.mpr fun _ ↦ by
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [hqx₂'.symm], mul_zero], mul_zero]

/-- Reduced single-letter destination joint PMF on `(Q × X₂) × U × Y`. -/
def cmacReducedDestJointPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) : PMF ((Q × X₂) × U × Y) :=
  pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦
    (cmacEffDestChannel pX₁ W (u, qx₂.2)).map fun y ↦ (qx₂, u, y)

/-- Pointwise mass formula for `cmacReducedDestJointPMF`. -/
@[simp]
theorem cmacReducedDestJointPMF_apply (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y) :
    cmacReducedDestJointPMF pQX₂ pU pX₁ W z =
      pQX₂ z.1 * pU z.1.1 z.2.1 * cmacEffDestChannel pX₁ W (z.2.1, z.1.2) z.2.2 :=
  reducedJointPMF_apply pQX₂ pU (cmacEffDestChannel pX₁ W) z

/-- Real-valued pointwise formula for `cmacReducedDestJointPMF`. -/
theorem toReal_cmacReducedDestJointPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y) :
    (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal =
      (pQX₂ z.1).toReal * (pU z.1.1 z.2.1).toReal *
        (cmacEffDestChannel pX₁ W (z.2.1, z.1.2) z.2.2).toReal := by
  simp only [cmacReducedDestJointPMF_apply, ENNReal.toReal_mul]

/-- Reduced single-letter eavesdropper joint PMF on `(Q × X₂) × U × Y₂`. -/
def cmacReducedEavesJointPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) : PMF ((Q × X₂) × U × Y₂) :=
  pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦
    (cmacEffEavesChannel pX₁ W (u, qx₂.2)).map fun y₂ ↦ (qx₂, u, y₂)

/-- Pointwise mass formula for `cmacReducedEavesJointPMF`. -/
@[simp]
theorem cmacReducedEavesJointPMF_apply (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y₂) :
    cmacReducedEavesJointPMF pQX₂ pU pX₁ W z =
      pQX₂ z.1 * pU z.1.1 z.2.1 * cmacEffEavesChannel pX₁ W (z.2.1, z.1.2) z.2.2 :=
  reducedJointPMF_apply pQX₂ pU (cmacEffEavesChannel pX₁ W) z

/-- Real-valued pointwise formula for `cmacReducedEavesJointPMF`. -/
theorem toReal_cmacReducedEavesJointPMF (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y₂) :
    (cmacReducedEavesJointPMF pQX₂ pU pX₁ W z).toReal =
      (pQX₂ z.1).toReal * (pU z.1.1 z.2.1).toReal *
        (cmacEffEavesChannel pX₁ W (z.2.1, z.1.2) z.2.2).toReal := by
  simp only [cmacReducedEavesJointPMF_apply, ENNReal.toReal_mul]

private lemma map_cmacSingleLetterPMF_proj {Z : Type*} (f : Y × Y₂ → Z)
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    (cmacSingleLetterPMF pQX₂ pU pX₁ W).map
        (fun ω ↦ ((ω.1, ω.2.2.2.1), ω.2.1, f ω.2.2.2.2)) =
      reducedJointPMF pQX₂ pU fun ux₂ ↦ ((pX₁ ux₂.1).bind fun x₁ ↦ W (x₁, ux₂.2)).map f := by
  rw [cmacSingleLetterPMF_def]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
  dsimp only [reducedJointPMF]
  congr 1; funext qx₂; congr 1; funext u
  rw [PMF.map_bind]
  congr 1; funext x₁
  rw [PMF.map_comp]; rfl

private lemma map_cmacSingleLetterPMF_dest (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    (cmacSingleLetterPMF pQX₂ pU pX₁ W).map
        (fun ω ↦ ((ω.1, ω.2.2.2.1), ω.2.1, ω.2.2.2.2.1)) =
      cmacReducedDestJointPMF pQX₂ pU pX₁ W :=
  map_cmacSingleLetterPMF_proj Prod.fst pQX₂ pU pX₁ W

private lemma map_cmacSingleLetterPMF_eaves (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    (cmacSingleLetterPMF pQX₂ pU pX₁ W).map
        (fun ω ↦ ((ω.1, ω.2.2.2.1), ω.2.1, ω.2.2.2.2.2)) =
      cmacReducedEavesJointPMF pQX₂ pU pX₁ W :=
  map_cmacSingleLetterPMF_proj Prod.snd pQX₂ pU pX₁ W

end EffectiveChannels

/-! ### Section 2: Single-Letter Information Densities, Variances, and Expectation Identities -/

section InfoDensitiesAndVariances

variable {Q U X₁ X₂ Y Y₂ : Type*}

/-- Conditional destination information density `log(W_Y(y | u, x₂) / p_{Y | Q, X₂}(y | q, x₂))`
in nats. -/
def cmacDestCondInfoDensity (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y) : ℝ :=
  Real.log ((cmacEffDestChannel pX₁ W (z.2.1, z.1.2) z.2.2).toReal /
    (cmacCondDestPMF pU pX₁ W z.1 z.2.2).toReal)

/-- Joint destination information density `log(W_Y(y | u, x₂) / p_Y(y))` in nats. -/
def cmacDestJointInfoDensity (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y) : ℝ :=
  Real.log ((cmacEffDestChannel pX₁ W (z.2.1, z.1.2) z.2.2).toReal /
    (cmacDestOutputPMF pQX₂ pU pX₁ W z.2.2).toReal)

/-- Conditional eavesdropper information density
`log(W_{Y₂}(y₂ | u, x₂) / p_{Y₂ | Q, X₂}(y₂ | q, x₂))` in nats. -/
def cmacEavesCondInfoDensity (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (z : (Q × X₂) × U × Y₂) : ℝ :=
  Real.log ((cmacEffEavesChannel pX₁ W (z.2.1, z.1.2) z.2.2).toReal /
    (cmacCondEavesPMF pU pX₁ W z.1 z.2.2).toReal)

/-- Single-letter variance of `cmacDestCondInfoDensity` under `cmacReducedDestJointPMF`. -/
def cmacDestCondInfoVariance [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) : ℝ :=
  ∑ z : (Q × X₂) × U × Y, (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal *
    (cmacDestCondInfoDensity pU pX₁ W z - ∑ w : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W w).toReal *
        cmacDestCondInfoDensity pU pX₁ W w) ^ 2

/-- Nonnegativity of `cmacDestCondInfoVariance`. -/
theorem cmacDestCondInfoVariance_nonneg [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    0 ≤ cmacDestCondInfoVariance pQX₂ pU pX₁ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Single-letter variance of `cmacDestJointInfoDensity` under `cmacReducedDestJointPMF`. -/
def cmacDestJointInfoVariance [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) : ℝ :=
  ∑ z : (Q × X₂) × U × Y, (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal *
    (cmacDestJointInfoDensity pQX₂ pU pX₁ W z - ∑ w : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W w).toReal *
        cmacDestJointInfoDensity pQX₂ pU pX₁ W w) ^ 2

/-- Nonnegativity of `cmacDestJointInfoVariance`. -/
theorem cmacDestJointInfoVariance_nonneg [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    0 ≤ cmacDestJointInfoVariance pQX₂ pU pX₁ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

/-- Single-letter variance of `cmacEavesCondInfoDensity` under `cmacReducedEavesJointPMF`. -/
def cmacEavesCondInfoVariance [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) : ℝ :=
  ∑ z : (Q × X₂) × U × Y₂, (cmacReducedEavesJointPMF pQX₂ pU pX₁ W z).toReal *
    (cmacEavesCondInfoDensity pU pX₁ W z - ∑ w : (Q × X₂) × U × Y₂,
      (cmacReducedEavesJointPMF pQX₂ pU pX₁ W w).toReal *
        cmacEavesCondInfoDensity pU pX₁ W w) ^ 2

/-- Nonnegativity of `cmacEavesCondInfoVariance`. -/
theorem cmacEavesCondInfoVariance_nonneg [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    0 ≤ cmacEavesCondInfoVariance pQX₂ pU pX₁ W :=
  Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)

end InfoDensitiesAndVariances

section SingleLetterExpectations

private lemma mul_log_div_eq_neg_log {c q : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) :
    c * q * Real.log (c / (c * q)) = c * q * (-Real.log q) := by
  rcases eq_or_lt_of_le hc with hc0 | hcpos; · rw [← hc0]; simp
  rcases eq_or_lt_of_le hq with hq0 | _; · rw [← hq0]; simp
  rw [div_mul_eq_div_div, div_self hcpos.ne', one_div, Real.log_inv]

private lemma sum_infoDensity_eq_sub {α : Type*} [Fintype α] (P Wval Qval : α → ℝ)
    (hP : ∀ a, 0 ≤ P a) (hW : ∀ a, 0 ≤ Wval a)
    (hQ : ∀ a, 0 < P a → 0 < Wval a → 0 < Qval a) :
    (∑ a : α, P a * Wval a * Real.log (Wval a / Qval a)) =
      (∑ a : α, P a * Wval a * (-Real.log (Qval a))) -
        ∑ a : α, P a * Real.negMulLog (Wval a) := by
  rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rcases eq_or_lt_of_le (hP a) with hp0 | hp; · simp [← hp0]
  rcases eq_or_lt_of_le (hW a) with hw0 | hw; · simp [← hw0]
  have hq : 0 < Qval a := hQ a hp hw
  rw [Real.log_div hw.ne' hq.ne', Real.negMulLog_def]; ring

private lemma pmf_toMeasure_real_singleton {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (p : PMF α) (a : α) :
    p.toMeasure.real {a} = (p a).toReal := by
  rw [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a)]

private lemma condEntropyReal_bind_pair_swap {α β : Type*} [Fintype α] [Fintype β]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (W : α → PMF β) :
    condEntropyReal ((p.bind fun a ↦ (W a).map fun b ↦ (a, b)).map Prod.swap).toMeasure =
      ∑ a : α, ∑ b : β, (p a).toReal * Real.negMulLog (W a b).toReal := by
  classical
  have hpair : ∀ (a : α) (b : β),
      (p.bind fun a' ↦ (W a').map fun b' ↦ (a', b')) (a, b) = p a * W a b := fun a b ↦ by
    rw [PMF.bind_apply, tsum_eq_single a]
    · rw [PMF.map_apply, tsum_eq_single b]
      · simp
      · intro b' hb'; simp [hb'.symm]
    · intro a' ha'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun _ ↦ by simp [ha'.symm], mul_zero]
  have hswap : ∀ (b : β) (a : α),
      (p.bind fun a' ↦ (W a').map fun b' ↦ (a', b')).map Prod.swap (b, a) = p a * W a b :=
    fun b a ↦ by
      rw [PMF.map_apply, tsum_eq_single (a, b)]
      · simp [hpair]
      · intro x hx
        have hne : (b, a) ≠ x.swap := fun h ↦ hx (by rcases x with ⟨_, _⟩; cases h; rfl)
        simp [hne]
  have hsnd : ((p.bind fun a ↦ (W a).map fun b ↦ (a, b)).map Prod.swap).toMeasure.snd =
      p.toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, PMF.map_comp]
    have hmap : ((p.bind fun a ↦ (W a).map fun b ↦ (a, b)).map (Prod.snd ∘ Prod.swap)) = p := by
      simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.snd_swap]
      have hconst : ∀ a : α, (W a).map (fun _ : β ↦ a) = PMF.pure a := fun a ↦ by
        ext a'; rw [PMF.map_apply, PMF.pure_apply]
        by_cases h : a' = a
        · subst h; simpa using (W a').tsum_coe
        · simp [h]
      simp_rw [hconst, PMF.bind_pure]
    rw [hmap]
  rw [condEntropyReal_def, hsnd]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pmf_toMeasure_real_singleton, pmf_toMeasure_real_singleton, hswap, ENNReal.toReal_mul,
    mul_log_div_eq_neg_log ENNReal.toReal_nonneg ENNReal.toReal_nonneg, Real.negMulLog_def]; ring

private lemma condEntropy_reduced_Z_given_UQX2 {Q U X₂ Z : Type*}
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Z]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (K : U × X₂ → PMF Z) :
    let J := reducedJointPMF pQX₂ pU K
    condEntropyRVReal (fun z : (Q × X₂) × U × Z ↦ z.2.2)
        (fun z ↦ (z.2.1, z.1.2, z.1.1)) J.toMeasure =
      ∑ qx₂ : Q × X₂, ∑ u : U, ∑ y : Z,
        (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal * Real.negMulLog (K (u, qx₂.2) y).toReal := by
  intro J
  let pV : PMF (U × X₂ × Q) := pQX₂.bind fun qx₂ ↦ (pU qx₂.1).map fun u ↦ (u, qx₂.2, qx₂.1)
  let K' : U × X₂ × Q → PMF Z := fun v ↦ K (v.1, v.2.1)
  have hmap : J.map (fun z ↦ (z.2.2, (z.2.1, z.1.2, z.1.1))) =
      (pV.bind fun a ↦ (K' a).map fun b ↦ (a, b)).map Prod.swap := by
    dsimp only [J, pV, K', reducedJointPMF]
    simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
    rfl
  rw [condEntropyRVReal_def, PMF.toMeasure_map _ _ (by fun_prop), hmap,
    condEntropyReal_bind_pair_swap]
  let eM : (U × X₂ × Q) ≃ ((Q × X₂) × U) :=
    { toFun := fun t ↦ ((t.2.2, t.2.1), t.1)
      invFun := fun t ↦ (t.2, t.1.2, t.1.1)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  rw [← eM.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun qx₂ _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
  have hpV : (pV (u, qx₂.2, qx₂.1)).toReal = (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal := by
    classical
    dsimp only [pV]
    rw [PMF.bind_apply, tsum_eq_single qx₂]
    · rw [PMF.map_apply, tsum_eq_single u]
      · simp [ENNReal.toReal_mul]
      · intro u' hu'; simp [hu'.symm]
    · intro qx₂' hqx₂'
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun u' ↦ by
        have hne : (u, qx₂.2, qx₂.1) ≠ (u', qx₂'.2, qx₂'.1) := fun h ↦ hqx₂' (by
          rcases qx₂ with ⟨q, x₂⟩; rcases qx₂' with ⟨q', x₂'⟩; cases h; rfl)
        simp [hne], mul_zero]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  change (pV (u, qx₂.2, qx₂.1)).toReal * Real.negMulLog (K (u, qx₂.2) y).toReal = _
  rw [hpV]

private lemma condEntropy_reduced_Z_given_QX2 {Q U X₂ Z : Type*}
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Z]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (K : U × X₂ → PMF Z) :
    let J := reducedJointPMF pQX₂ pU K
    let condK : Q × X₂ → PMF Z := fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ K (u, qx₂.2)
    condEntropyRVReal (fun z : (Q × X₂) × U × Z ↦ z.2.2)
        (fun z ↦ (z.1.2, z.1.1)) J.toMeasure =
      ∑ qx₂ : Q × X₂, ∑ u : U, ∑ y : Z,
        (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal * (K (u, qx₂.2) y).toReal *
          (-Real.log (condK qx₂ y).toReal) := by
  intro J condK
  have hmap : J.map (fun z ↦ (z.2.2, (z.1.2, z.1.1))) =
      ((pQX₂.map Prod.swap).bind fun x₂q ↦ (condK x₂q.swap).map fun y ↦ (x₂q, y)).map
        Prod.swap := by
    dsimp only [J, condK, reducedJointPMF]
    simp only [PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, Prod.swap_swap]
    rfl
  rw [condEntropyRVReal_def, PMF.toMeasure_map _ _ (by fun_prop), hmap,
    condEntropyReal_bind_pair_swap, ← (Equiv.prodComm Q X₂).sum_comp]
  refine Finset.sum_congr rfl fun qx₂ _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ (α := U))]
  have hswap_p : (pQX₂.map Prod.swap qx₂.swap).toReal = (pQX₂ qx₂).toReal := by
    classical
    rw [PMF.map_apply, tsum_eq_single qx₂]
    · simp
    · intro qx₂' hqx₂'
      have hne : qx₂.swap ≠ qx₂'.swap := fun h ↦ hqx₂' (Prod.swap_injective h.symm)
      simp [hne]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hcondK : (condK qx₂ y).toReal =
      ∑ u : U, (pU qx₂.1 u).toReal * (K (u, qx₂.2) y).toReal := by
    dsimp only [condK]
    rw [PMF.bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun u _ ↦
        ENNReal.mul_ne_top ((pU qx₂.1).apply_ne_top u) ((K (u, qx₂.2)).apply_ne_top y)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.toReal_mul
  change (pQX₂.map Prod.swap qx₂.swap).toReal * Real.negMulLog (condK qx₂.swap.swap y).toReal = _
  rw [hswap_p, Prod.swap_swap, Real.negMulLog_def]
  conv_lhs => rw [show (pQX₂ qx₂).toReal * (-((condK qx₂ y).toReal) * Real.log (condK qx₂ y).toReal)
    = (pQX₂ qx₂).toReal * (condK qx₂ y).toReal * (-Real.log (condK qx₂ y).toReal) by ring]
  rw [hcondK, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma shannonEntropy_reduced_Z {Q U X₂ Z : Type*}
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Z]
    [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (K : U × X₂ → PMF Z) :
    let J := reducedJointPMF pQX₂ pU K
    let outK : PMF Z := pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ K (u, qx₂.2)
    shannonEntropyRVReal (fun z : (Q × X₂) × U × Z ↦ z.2.2) J.toMeasure =
      ∑ qx₂ : Q × X₂, ∑ u : U, ∑ y : Z,
        (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal * (K (u, qx₂.2) y).toReal *
          (-Real.log (outK y).toReal) := by
  intro J outK
  rw [shannonEntropyRVReal_def, shannonEntropyReal_def]
  have hmeas : Measurable (fun z : (Q × X₂) × U × Z ↦ z.2.2) := by fun_prop
  have hmap : J.map (fun z ↦ z.2.2) = outK := by
    dsimp only [J, outK, reducedJointPMF]
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def]
    congr 1; funext qx₂; congr 1; funext u
    exact PMF.map_id (K (u, qx₂.2))
  have hmarg : ∀ y : Z, (J.toMeasure.map fun z ↦ z.2.2).real {y} = (outK y).toReal := fun y ↦ by
    rw [PMF.toMeasure_map _ _ hmeas, hmap, pmf_toMeasure_real_singleton]
  have hout : ∀ y : Z, (outK y).toReal =
      ∑ qx₂ : Q × X₂, ∑ u : U, (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal * (K (u, qx₂.2) y).toReal :=
    fun y ↦ by
      dsimp only [outK]
      rw [PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun qx₂ _ ↦
          ENNReal.mul_ne_top (pQX₂.apply_ne_top _) (PMF.apply_ne_top _ _)]
      refine Finset.sum_congr rfl fun qx₂ _ ↦ ?_
      rw [ENNReal.toReal_mul, PMF.bind_apply, tsum_fintype,
        ENNReal.toReal_sum fun u _ ↦
          ENNReal.mul_ne_top ((pU qx₂.1).apply_ne_top _) ((K _).apply_ne_top _),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [ENNReal.toReal_mul]; ring
  calc ∑ y : Z, Real.negMulLog ((J.toMeasure.map fun z ↦ z.2.2).real {y})
      = ∑ y : Z, (outK y).toReal * (-Real.log (outK y).toReal) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hmarg y, Real.negMulLog_def]; ring
    _ = ∑ y : Z, ∑ qx₂ : Q × X₂, ∑ u : U,
          (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal * (K (u, qx₂.2) y).toReal *
            (-Real.log (outK y).toReal) := by
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [hout y, Finset.sum_mul]
        exact Finset.sum_congr rfl fun qx₂ _ ↦ Finset.sum_mul _ _ _
    _ = ∑ qx₂ : Q × X₂, ∑ u : U, ∑ y : Z,
          (pQX₂ qx₂).toReal * (pU qx₂.1 u).toReal * (K (u, qx₂.2) y).toReal *
            (-Real.log (outK y).toReal) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun qx₂ _ ↦ Finset.sum_comm

private lemma pos_bind_toReal_of_term {α β : Type*} [Finite α]
    (p : PMF α) (K : α → PMF β) {a : α} {b : β}
    (hp : 0 < (p a).toReal) (hK : 0 < (K a b).toReal) :
    0 < (p.bind K b).toReal := by
  have := Fintype.ofFinite α
  rw [PMF.bind_apply, tsum_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (p.apply_ne_top x) ((K x).apply_ne_top b)]
  refine lt_of_lt_of_le (mul_pos hp hK) ?_
  rw [← ENNReal.toReal_mul]
  exact Finset.single_le_sum (f := fun x : α ↦ (p x * K x b).toReal)
    (fun _ _ ↦ ENNReal.toReal_nonneg) (Finset.mem_univ a)

private lemma sum_reducedCondInfoDensity_eq {Q U X₂ Z : Type*}
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Z]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (K : U × X₂ → PMF Z) :
    let J := reducedJointPMF pQX₂ pU K
    let condK : Q × X₂ → PMF Z := fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ K (u, qx₂.2)
    (∑ z : (Q × X₂) × U × Z,
      (J z).toReal * Real.log ((K (z.2.1, z.1.2) z.2.2).toReal / (condK z.1 z.2.2).toReal)) =
      condMutualInfoRVReal (fun z : (Q × X₂) × U × Z ↦ z.2.1) (fun z ↦ z.2.2)
        (fun z ↦ (z.1.2, z.1.1)) J.toMeasure := by
  intro J condK
  rw [condMutualInfoRVReal_comm (by fun_prop) (by fun_prop) (by fun_prop),
    condMutualInfoRVReal_eq_cond_sub (by fun_prop) (by fun_prop) (by fun_prop),
    condEntropy_reduced_Z_given_QX2, condEntropy_reduced_Z_given_UQX2]
  have hlhs := sum_infoDensity_eq_sub
    (P := fun z : (Q × X₂) × U × Z ↦ (pQX₂ z.1).toReal * (pU z.1.1 z.2.1).toReal)
    (Wval := fun z ↦ (K (z.2.1, z.1.2) z.2.2).toReal)
    (Qval := fun z ↦ (condK z.1 z.2.2).toReal)
    (fun _ ↦ by positivity) (fun _ ↦ ENNReal.toReal_nonneg) (fun z hP hW ↦
      pos_bind_toReal_of_term (pU z.1.1) (fun u ↦ K (u, z.1.2))
        (pos_of_mul_pos_right hP ENNReal.toReal_nonneg) hW)
  have hJ : ∀ z : (Q × X₂) × U × Z,
      (J z).toReal = (pQX₂ z.1).toReal * (pU z.1.1 z.2.1).toReal *
        (K (z.2.1, z.1.2) z.2.2).toReal := fun z ↦ by
    simp only [J, reducedJointPMF_apply, ENNReal.toReal_mul]
  simp_rw [hJ]; rw [hlhs]; simp only [Fintype.sum_prod_type]; rfl

private lemma sum_reducedJointInfoDensity_eq {Q U X₂ Z : Type*}
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Z]
    [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [MeasurableSpace U] [MeasurableSingletonClass U]
    [MeasurableSpace X₂] [MeasurableSingletonClass X₂]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (K : U × X₂ → PMF Z) :
    let J := reducedJointPMF pQX₂ pU K
    let outK : PMF Z := pQX₂.bind fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ K (u, qx₂.2)
    (∑ z : (Q × X₂) × U × Z,
      (J z).toReal * Real.log ((K (z.2.1, z.1.2) z.2.2).toReal / (outK z.2.2).toReal)) =
      (mutualInfoRV (fun z : (Q × X₂) × U × Z ↦ (z.2.1, z.1.2, z.1.1)) (fun z ↦ z.2.2)
        J.toMeasure).toReal := by
  intro J outK
  rw [mutualInfoRV_comm (by fun_prop) (by fun_prop),
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal (by fun_prop) (by fun_prop),
    shannonEntropy_reduced_Z, condEntropy_reduced_Z_given_UQX2]
  have hlhs := sum_infoDensity_eq_sub
    (P := fun z : (Q × X₂) × U × Z ↦ (pQX₂ z.1).toReal * (pU z.1.1 z.2.1).toReal)
    (Wval := fun z ↦ (K (z.2.1, z.1.2) z.2.2).toReal)
    (Qval := fun z ↦ (outK z.2.2).toReal)
    (fun _ ↦ by positivity) (fun _ ↦ ENNReal.toReal_nonneg) (fun z hP hW ↦
      pos_bind_toReal_of_term pQX₂ (fun qx₂ ↦ (pU qx₂.1).bind fun u ↦ K (u, qx₂.2))
        (pos_of_mul_pos_left hP ENNReal.toReal_nonneg)
        (pos_bind_toReal_of_term (pU z.1.1) (fun u ↦ K (u, z.1.2))
          (pos_of_mul_pos_right hP ENNReal.toReal_nonneg) hW))
  have hJ : ∀ z : (Q × X₂) × U × Z,
      (J z).toReal = (pQX₂ z.1).toReal * (pU z.1.1 z.2.1).toReal *
        (K (z.2.1, z.1.2) z.2.2).toReal := fun z ↦ by
    simp only [J, reducedJointPMF_apply, ENNReal.toReal_mul]
  simp_rw [hJ]; rw [hlhs]; simp only [Fintype.sum_prod_type]; rfl

private lemma condMutualInfoRVReal_comp_map {Ω Ω' α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ]
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {π : Ω → Ω'} (hπ : Measurable π)
    {A : Ω' → α} {B : Ω' → β} {C : Ω' → γ}
    (hA : Measurable A) (hB : Measurable B) (hC : Measurable C) :
    condMutualInfoRVReal (A ∘ π) (B ∘ π) (C ∘ π) P = condMutualInfoRVReal A B C (P.map π) := by
  have : IsProbabilityMeasure (P.map π) :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ]; simp⟩
  rw [condMutualInfoRVReal_eq_cond_sub (hA.comp hπ).aemeasurable (hB.comp hπ).aemeasurable
      (hC.comp hπ).aemeasurable,
    condMutualInfoRVReal_eq_cond_sub hA.aemeasurable hB.aemeasurable hC.aemeasurable,
    condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def, condEntropyRVReal_def,
    Measure.map_map (hA.prodMk hC) hπ,
    Measure.map_map (hA.prodMk (hB.prodMk hC)) hπ]; rfl

variable {Q U X₁ X₂ Y Y₂ : Type*}
  [MeasurableSpace Q] [MeasurableSpace U] [MeasurableSpace X₁]
  [MeasurableSpace X₂] [MeasurableSpace Y] [MeasurableSpace Y₂]

/-- Single-letter expectation of `cmacDestCondInfoDensity` equals `I(U; Y | X₂, Q)` in nats. -/
theorem sum_cmacDestCondInfoDensity_eq
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y]
    [MeasurableSingletonClass Q] [MeasurableSingletonClass U]
    [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    (∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal *
        cmacDestCondInfoDensity pU pX₁ W z) =
      condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.1)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W) := by
  let π : Q × U × X₁ × X₂ × Y × Y₂ → (Q × X₂) × U × Y :=
    fun ω ↦ ((ω.1, ω.2.2.2.1), ω.2.1, ω.2.2.2.2.1)
  have hmap : (cmacSingleLetterMeasure pQX₂ pU pX₁ W).map π =
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W).toMeasure := by
    rw [cmacSingleLetterMeasure_def, PMF.toMeasure_map _ _ (by fun_prop),
      map_cmacSingleLetterPMF_dest]
  have heq := condMutualInfoRVReal_comp_map (P := cmacSingleLetterMeasure pQX₂ pU pX₁ W)
    (π := π) (by fun_prop) (A := fun z : (Q × X₂) × U × Y ↦ z.2.1) (B := fun z ↦ z.2.2)
    (C := fun z ↦ (z.1.2, z.1.1)) (by fun_prop) (by fun_prop) (by fun_prop)
  rw [hmap] at heq
  exact (sum_reducedCondInfoDensity_eq pQX₂ pU (cmacEffDestChannel pX₁ W)).trans heq.symm

/-- Single-letter expectation of `cmacDestJointInfoDensity` equals `I(U, X₂, Q; Y)` in nats. -/
theorem sum_cmacDestJointInfoDensity_eq
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y]
    [MeasurableSingletonClass Q] [MeasurableSingletonClass U]
    [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    (∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal *
        cmacDestJointInfoDensity pQX₂ pU pX₁ W z) =
      (mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1)) (fun ω ↦ ω.2.2.2.2.1)
        (cmacSingleLetterMeasure pQX₂ pU pX₁ W)).toReal := by
  let π : Q × U × X₁ × X₂ × Y × Y₂ → (Q × X₂) × U × Y :=
    fun ω ↦ ((ω.1, ω.2.2.2.1), ω.2.1, ω.2.2.2.2.1)
  have hmap : (cmacSingleLetterMeasure pQX₂ pU pX₁ W).map π =
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W).toMeasure := by
    rw [cmacSingleLetterMeasure_def, PMF.toMeasure_map _ _ (by fun_prop),
      map_cmacSingleLetterPMF_dest]
  have hmi : mutualInfoRV (fun ω ↦ (ω.2.1, ω.2.2.2.1, ω.1)) (fun ω ↦ ω.2.2.2.2.1)
      (cmacSingleLetterMeasure pQX₂ pU pX₁ W) =
      mutualInfoRV (fun z : (Q × X₂) × U × Y ↦ (z.2.1, z.1.2, z.1.1)) (fun z ↦ z.2.2)
        (cmacReducedDestJointPMF pQX₂ pU pX₁ W).toMeasure := by
    rw [mutualInfoRV_def, mutualInfoRV_def, ← hmap, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [hmi]
  exact sum_reducedJointInfoDensity_eq pQX₂ pU (cmacEffDestChannel pX₁ W)

/-- Single-letter expectation of `cmacEavesCondInfoDensity` equals `I(U; Y₂ | X₂, Q)` in nats. -/
theorem sum_cmacEavesCondInfoDensity_eq
    [Fintype Q] [Fintype U] [Fintype X₂] [Fintype Y₂]
    [MeasurableSingletonClass Q] [MeasurableSingletonClass U]
    [MeasurableSingletonClass X₂] [MeasurableSingletonClass Y₂]
    (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    (∑ z : (Q × X₂) × U × Y₂,
      (cmacReducedEavesJointPMF pQX₂ pU pX₁ W z).toReal *
        cmacEavesCondInfoDensity pU pX₁ W z) =
      condMutualInfoRVReal (fun ω ↦ ω.2.1) (fun ω ↦ ω.2.2.2.2.2)
        (fun ω ↦ (ω.2.2.2.1, ω.1)) (cmacSingleLetterMeasure pQX₂ pU pX₁ W) := by
  let π : Q × U × X₁ × X₂ × Y × Y₂ → (Q × X₂) × U × Y₂ :=
    fun ω ↦ ((ω.1, ω.2.2.2.1), ω.2.1, ω.2.2.2.2.2)
  have hmap : (cmacSingleLetterMeasure pQX₂ pU pX₁ W).map π =
      (cmacReducedEavesJointPMF pQX₂ pU pX₁ W).toMeasure := by
    rw [cmacSingleLetterMeasure_def, PMF.toMeasure_map _ _ (by fun_prop),
      map_cmacSingleLetterPMF_eaves]
  have heq := condMutualInfoRVReal_comp_map (P := cmacSingleLetterMeasure pQX₂ pU pX₁ W)
    (π := π) (by fun_prop) (A := fun z : (Q × X₂) × U × Y₂ ↦ z.2.1) (B := fun z ↦ z.2.2)
    (C := fun z ↦ (z.1.2, z.1.1)) (by fun_prop) (by fun_prop) (by fun_prop)
  rw [hmap] at heq
  exact (sum_reducedCondInfoDensity_eq pQX₂ pU (cmacEffEavesChannel pX₁ W)).trans heq.symm

end SingleLetterExpectations

/-! ### Section 3: Block Joint Law, Threshold Sets, Chebyshev Bounds, and Collisions -/

section BlockLawsAndConcentration

variable {Q U X₁ X₂ Y Y₂ : Type*}

private def triplePiEquiv (n : ℕ) (A B C : Type*) :
    ((Fin n → A) × (Fin n → B) × (Fin n → C)) ≃ (Fin n → A × B × C) where
  toFun z i := (z.1 i, z.2.1 i, z.2.2 i)
  invFun w := (fun i ↦ (w i).1, fun i ↦ (w i).2.1, fun i ↦ (w i).2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- $n$-letter block destination joint PMF obtained by coordinate separation of the $n$-fold
product of `cmacReducedDestJointPMF`. -/
def cmacBlockDestJointPMF (n : ℕ) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) :
    PMF ((Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :=
  (PMF.pi fun _ : Fin n ↦ cmacReducedDestJointPMF pQX₂ pU pX₁ W).map
    (triplePiEquiv n (Q × X₂) U Y).symm

/-- Product-law factorization equating `cmacBlockDestJointPMF` with `PMF.pi`. -/
theorem cmacBlockDestJointPMF_eq_pi (n : ℕ) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :
    cmacBlockDestJointPMF n pQX₂ pU pX₁ W z =
      PMF.pi (fun _ : Fin n ↦ cmacReducedDestJointPMF pQX₂ pU pX₁ W)
        (fun i ↦ (z.1 i, z.2.1 i, z.2.2 i)) := by
  classical
  change ((PMF.pi fun _ : Fin n ↦ cmacReducedDestJointPMF pQX₂ pU pX₁ W).map
    (triplePiEquiv n (Q × X₂) U Y).symm) z = _
  rw [PMF.map_apply, tsum_eq_single (triplePiEquiv n (Q × X₂) U Y z)]
  · simp [triplePiEquiv]
  · intro w hw
    have hne : z ≠ (triplePiEquiv n (Q × X₂) U Y).symm w := fun h ↦
      hw ((triplePiEquiv n (Q × X₂) U Y).symm_apply_eq.mp h.symm)
    simp [hne]

/-- Pointwise evaluation of `cmacBlockDestJointPMF`. -/
@[simp]
theorem cmacBlockDestJointPMF_apply (n : ℕ) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :
    cmacBlockDestJointPMF n pQX₂ pU pX₁ W z =
      PMF.pi (fun _ : Fin n ↦ pQX₂) z.1 *
        PMF.pi (fun i ↦ pU (z.1 i).1) z.2.1 *
        PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2 := by
  rw [cmacBlockDestJointPMF_eq_pi, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ ↦ cmacReducedDestJointPMF_apply pQX₂ pU pX₁ W _

/-- Real-valued pointwise formula for `cmacBlockDestJointPMF`. -/
theorem toReal_cmacBlockDestJointPMF (n : ℕ) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U)
    (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :
    (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal =
      (PMF.pi (fun _ : Fin n ↦ pQX₂) z.1).toReal *
        (PMF.pi (fun i ↦ pU (z.1 i).1) z.2.1).toReal *
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2).toReal := by
  simp only [cmacBlockDestJointPMF_apply, ENNReal.toReal_mul]

/-- Conditional likelihood-ratio threshold set for destination decoding given `(Q^n, X₂^n)`. -/
def cmacDestCondThresholdSet (n : ℕ) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₁ : ℝ) :
    Set ((Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :=
  {z | Real.exp τ₁ *
      (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (z.1 i)) z.2.2).toReal <
    (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2).toReal}

/-- Membership characterization for `cmacDestCondThresholdSet`. -/
theorem mem_cmacDestCondThresholdSet_iff {n : ℕ} {pU : Q → PMF U} {pX₁ : U → PMF X₁}
    {W : CMACTransitionKernel X₁ X₂ Y Y₂} {τ₁ : ℝ}
    {z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)} :
    z ∈ cmacDestCondThresholdSet n pU pX₁ W τ₁ ↔
      Real.exp τ₁ * (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (z.1 i)) z.2.2).toReal <
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2).toReal :=
  Iff.rfl

/-- Joint likelihood-ratio threshold set for destination decoding of `(Q^n, X₂^n, U^n)`. -/
def cmacDestJointThresholdSet (n : ℕ) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₀ : ℝ) :
    Set ((Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :=
  {z | Real.exp τ₀ *
      (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) z.2.2).toReal <
    (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2).toReal}

/-- Membership characterization for `cmacDestJointThresholdSet`. -/
theorem mem_cmacDestJointThresholdSet_iff {n : ℕ} {pQX₂ : PMF (Q × X₂)} {pU : Q → PMF U}
    {pX₁ : U → PMF X₁} {W : CMACTransitionKernel X₁ X₂ Y Y₂} {τ₀ : ℝ}
    {z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)} :
    z ∈ cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀ ↔
      Real.exp τ₀ * (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) z.2.2).toReal <
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2).toReal :=
  Iff.rfl

private lemma piSplit_toReal {ι α : Type*} [Fintype ι] [DecidableEq ι] (μ : PMF α) (i : ι)
    (a : α) (rest : {k // k ≠ i} → α) :
    (PMF.pi (fun _ : ι ↦ μ) ((Equiv.piSplitAt i (fun _ ↦ α)).symm (a, rest))).toReal =
      (μ a).toReal * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := by
  let eqv := (Equiv.piSplitAt i (fun _ ↦ α)).symm
  rw [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : eqv (a, rest) i = a := by simp [eqv]
  rw [hi]; congr 1; rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
  let esub : ↥(Finset.univ.erase i) ≃ {k : ι // k ≠ i} :=
    { toFun := fun k ↦ ⟨k.1, (Finset.mem_erase.mp k.2).1⟩
      invFun := fun k ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← esub.symm.prod_comp]; refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hk : eqv (a, rest) k.1 = rest k := by simp [eqv, k.2]
  change (μ (eqv (a, rest) k.1)).toReal = (μ (rest k)).toReal; rw [hk]

private lemma sum_pi_eval_mul {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
    (μ : PMF α) (g : α → ℝ) (i : ι) :
    (∑ w : ι → α, (PMF.pi (fun _ : ι ↦ μ) w).toReal * g (w i)) =
      ∑ a : α, (μ a).toReal * g a := by
  let eqv := (Equiv.piSplitAt i (fun _ : ι ↦ α)).symm
  rw [← eqv.sum_comp, Fintype.sum_prod_type]
  have hterm : ∀ (a : α) (rest : {k : ι // k ≠ i} → α),
      (PMF.pi (fun _ : ι ↦ μ) (eqv (a, rest))).toReal * g (eqv (a, rest) i) =
        ((μ a).toReal * g a) * (PMF.pi (fun _ : {k // k ≠ i} ↦ μ) rest).toReal := fun a rest ↦ by
    have hi : eqv (a, rest) i = a := by simp [eqv]
    rw [hi, piSplit_toReal μ i a rest]; ring
  simp_rw [hterm, ← Finset.mul_sum,
    (PMF.pi (fun _ : {k : ι // k ≠ i} ↦ μ)).sum_toReal_eq_one, mul_one]

private lemma sum_pi_pair_mul {α : Type*} [Fintype α] {M : ℕ} (μ : PMF α) {m m' : Fin M}
    (hne : m' ≠ m) (G : α → α → ℝ) :
    (∑ c : Fin M → α, (PMF.pi (fun _ : Fin M ↦ μ) c).toReal * G (c m) (c m')) =
      ∑ a : α, ∑ b : α, (μ a).toReal * (μ b).toReal * G a b := by
  let eqv1 := (Equiv.piSplitAt m (fun _ : Fin M ↦ α)).symm
  let j₀ : {j : Fin M // j ≠ m} := ⟨m', hne⟩
  rw [← eqv1.sum_comp, Fintype.sum_prod_type]
  have hs1 : ∀ (a : α) (rest : {j : Fin M // j ≠ m} → α),
      (PMF.pi (fun _ : Fin M ↦ μ) (eqv1 (a, rest))).toReal * G (eqv1 (a, rest) m)
          (eqv1 (a, rest) m') =
        (μ a).toReal * ((PMF.pi (fun _ : {j // j ≠ m} ↦ μ) rest).toReal * G a (rest j₀)) :=
    fun a rest ↦ by
      have h1 : eqv1 (a, rest) m = a := by simp [eqv1]
      have h2 : eqv1 (a, rest) m' = rest j₀ := by simp [eqv1, j₀, hne]
      rw [h1, h2, piSplit_toReal μ m a rest]; ring
  simp_rw [hs1, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [sum_pi_eval_mul μ (G a) j₀, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma sum_pi_centered_sq {α : Type*} [Fintype α] (n : ℕ) (μ : PMF α) {g : α → ℝ}
    (hmean : ∑ a : α, (μ a).toReal * g a = 0) :
    (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
  have hexp : ∀ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (∑ i : Fin n, g (w i)) ^ 2 =
      ∑ i : Fin n, ∑ j : Fin n, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j)) :=
    fun w ↦ by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp]; rw [Finset.sum_comm]
  have houter : ∀ i : Fin n, (∑ w : Fin n → α, ∑ j : Fin n,
        (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
        ∑ a : α, (μ a).toReal * (g a) ^ 2 := fun i ↦ by
    rw [Finset.sum_comm]
    have hpair : ∀ j : Fin n,
        (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * (g (w i) * g (w j))) =
          if j = i then ∑ a : α, (μ a).toReal * (g a) ^ 2 else 0 := fun j ↦ by
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte, ← sq]; exact sum_pi_eval_mul μ (fun a ↦ (g a) ^ 2) j
      · simp only [hji, ↓reduceIte]; rw [sum_pi_pair_mul μ hji (fun a b ↦ g a * g b)]
        have hfac : ∀ a : α, (∑ b : α, (μ a).toReal * (μ b).toReal * (g a * g b)) =
            ((μ a).toReal * g a) * ∑ b : α, (μ b).toReal * g b := fun a ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [hfac, ← Finset.sum_mul, hmean, zero_mul]
    simp_rw [hpair]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [houter]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma sum_pi_chebyshev_lower {α : Type*} [Fintype α] {n : ℕ} (hn : 1 ≤ n)
    (μ : PMF α) (f : α → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    let m := ∑ a : α, (μ a).toReal * f a
    (∑ w : Fin n → α,
      {w : Fin n → α | (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)}.indicator
        (fun w ↦ (PMF.pi (fun _ : Fin n ↦ μ) w).toReal) w) ≤
      (∑ a : α, (μ a).toReal * (f a - m) ^ 2) / ((n : ℝ) * δ ^ 2) := by
  intro m
  let g : α → ℝ := fun a ↦ f a - m
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnδ_pos : 0 < (n : ℝ) * δ := mul_pos hn_pos hδ
  have hmean : ∑ a : α, (μ a).toReal * g a = 0 := by
    simp only [g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, μ.sum_toReal_eq_one,
      one_mul, m, sub_self]
  have hvar : (∑ w : Fin n → α, (PMF.pi (fun _ : Fin n ↦ μ) w).toReal *
      ((∑ i : Fin n, f (w i)) - (n : ℝ) * m) ^ 2) =
      (n : ℝ) * ∑ a : α, (μ a).toReal * (g a) ^ 2 := by
    have heq : ∀ w : Fin n → α, (∑ i : Fin n, f (w i)) - (n : ℝ) * m = ∑ i : Fin n, g (w i) :=
      fun w ↦ by
        simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    simp_rw [heq]; exact sum_pi_centered_sq n μ hmean
  have hpoint : ∀ w : Fin n → α,
      {w : Fin n → α | (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)}.indicator
        (fun w ↦ (PMF.pi (fun _ : Fin n ↦ μ) w).toReal) w * ((n : ℝ) * δ) ^ 2 ≤
      (PMF.pi (fun _ : Fin n ↦ μ) w).toReal * ((∑ i : Fin n, f (w i)) - (n : ℝ) * m) ^ 2 :=
    fun w ↦ by
      by_cases hw : (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ)
      · rw [Set.indicator_of_mem hw]
        have hdiff : (n : ℝ) * δ ≤ -((∑ i : Fin n, f (w i)) - (n : ℝ) * m) := by linarith
        exact mul_le_mul_of_nonneg_left (by nlinarith [mul_self_le_mul_self hnδ_pos.le hdiff])
          ENNReal.toReal_nonneg
      · rw [Set.indicator_of_notMem hw, zero_mul]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hsum := (Finset.sum_le_sum fun w _ ↦ hpoint w).trans_eq hvar
  rw [← Finset.sum_mul] at hsum; rw [le_div_iff₀ (mul_pos hn_pos (sq_pos_of_pos hδ))]; nlinarith

private lemma pos_of_prod_pos_fin {n : ℕ} {u : Fin n → ℝ} (hu : ∀ j, 0 ≤ u j)
    (hprod : 0 < ∏ j : Fin n, u j) (i : Fin n) : 0 < u i :=
  lt_of_le_of_ne (hu i) (Ne.symm fun h0 ↦ hprod.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0))

private lemma sum_log_ratio_le_of_not_exp_lt {n : ℕ} {a b : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) {τ : ℝ}
    (hnot : ¬ Real.exp τ * (∏ i : Fin n, b i) < ∏ i : Fin n, a i) :
    (∑ i : Fin n, Real.log (a i / b i)) ≤ τ := by
  have hprod_a : 0 < ∏ i : Fin n, a i := Finset.prod_pos fun i _ ↦ ha i
  have hprod_b : 0 < ∏ i : Fin n, b i := Finset.prod_pos fun i _ ↦ hb i
  have hratio : (∏ i : Fin n, a i) / (∏ i : Fin n, b i) ≤ Real.exp τ :=
    (div_le_iff₀ hprod_b).mpr (by simpa [mul_comm] using not_lt.mp hnot)
  have hsum : (∑ i : Fin n, Real.log (a i / b i)) =
      Real.log ((∏ i : Fin n, a i) / (∏ i : Fin n, b i)) := by
    rw [← Finset.prod_div_distrib, Real.log_prod fun i _ ↦ (div_pos (ha i) (hb i)).ne']
  rw [hsum]
  exact (Real.log_le_log (div_pos hprod_a hprod_b) hratio).trans_eq (Real.log_exp τ)

private lemma chebyshev_not_threshold_aux [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qPMF : Q × X₂ → PMF Y) {δ : ℝ} (hδ : 0 < δ)
    (hq_pos : ∀ z : (Q × X₂) × U × Y,
      0 < (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal →
      0 < (qPMF z.1 z.2.2).toReal) :
    let f : (Q × X₂) × U × Y → ℝ := fun z ↦
      Real.log ((cmacEffDestChannel pX₁ W (z.2.1, z.1.2) z.2.2).toReal / (qPMF z.1 z.2.2).toReal)
    let m := ∑ z : (Q × X₂) × U × Y, (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * f z
    let S : Set ((Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y)) :=
      {z | Real.exp ((n : ℝ) * (m - δ)) * (PMF.pi (fun i ↦ qPMF (z.1 i)) z.2.2).toReal <
        (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (z.2.1 i, (z.1 i).2)) z.2.2).toReal}
    (∑ z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y),
      Sᶜ.indicator (fun z ↦ (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal) z) ≤
      (∑ z : (Q × X₂) × U × Y,
        (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * (f z - m) ^ 2) /
        ((n : ℝ) * δ ^ 2) := by
  intro f m S
  refine le_trans ?_
    (sum_pi_chebyshev_lower hn (cmacReducedDestJointPMF pQX₂ pU pX₁ W) f hδ)
  rw [← (triplePiEquiv n (Q × X₂) U Y).symm.sum_comp]
  refine Finset.sum_le_sum fun w _ ↦ ?_
  let z := (triplePiEquiv n (Q × X₂) U Y).symm w
  have hz_eq : (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal =
      (PMF.pi (fun _ : Fin n ↦ cmacReducedDestJointPMF pQX₂ pU pX₁ W) w).toReal := by
    rw [cmacBlockDestJointPMF_eq_pi]; rfl
  by_cases hmem : z ∈ Sᶜ
  · rw [Set.indicator_of_mem hmem, hz_eq]
    rcases eq_or_lt_of_le (ENNReal.toReal_nonneg
      (a := PMF.pi (fun _ : Fin n ↦ cmacReducedDestJointPMF pQX₂ pU pX₁ W) w)) with h0 | hpos
    · rw [← h0]; exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _
    · have hwi_pos : ∀ i : Fin n, 0 < (cmacReducedDestJointPMF pQX₂ pU pX₁ W (w i)).toReal := by
        rw [PMF.pi_apply, ENNReal.toReal_prod] at hpos
        exact fun i ↦ pos_of_prod_pos_fin (fun _ ↦ ENNReal.toReal_nonneg) hpos i
      have ha_pos : ∀ i : Fin n,
          0 < (cmacEffDestChannel pX₁ W ((w i).2.1, (w i).1.2) (w i).2.2).toReal := fun i ↦ by
        have hi := hwi_pos i
        rw [toReal_cmacReducedDestJointPMF] at hi
        exact pos_of_mul_pos_right hi (by positivity)
      have hb_pos : ∀ i : Fin n, 0 < (qPMF (w i).1 (w i).2.2).toReal := fun i ↦
        hq_pos (w i) (hwi_pos i)
      have hnot : ¬ Real.exp ((n : ℝ) * (m - δ)) *
          (∏ i : Fin n, (qPMF (w i).1 (w i).2.2).toReal) <
          ∏ i : Fin n, (cmacEffDestChannel pX₁ W ((w i).2.1, (w i).1.2) (w i).2.2).toReal := by
        intro hlt
        apply hmem
        change Real.exp ((n : ℝ) * (m - δ)) *
            (PMF.pi (fun i ↦ qPMF (w i).1) (fun i ↦ (w i).2.2)).toReal <
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W ((w i).2.1, (w i).1.2))
            (fun i ↦ (w i).2.2)).toReal
        rwa [PMF.pi_apply, PMF.pi_apply, ENNReal.toReal_prod, ENNReal.toReal_prod]
      have hle : (∑ i : Fin n, f (w i)) ≤ (n : ℝ) * (m - δ) :=
        sum_log_ratio_le_of_not_exp_lt ha_pos hb_pos hnot
      rw [Set.indicator_of_mem hle]
  · rw [Set.indicator_of_notMem hmem]
    exact Set.indicator_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg) _

/-- Chebyshev lower-tail bound for failing the conditional destination threshold set
`cmacDestCondThresholdSet`. -/
theorem chebyshev_not_cmacDestCondThresholdSet [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {δ : ℝ} (hδ : 0 < δ) :
    let I₁ := ∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestCondInfoDensity pU pX₁ W z
    (∑ z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y),
      (cmacDestCondThresholdSet n pU pX₁ W ((n : ℝ) * (I₁ - δ)))ᶜ.indicator
        (fun z ↦ (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal) z) ≤
      cmacDestCondInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) := by
  refine chebyshev_not_threshold_aux hn pQX₂ pU pX₁ W (cmacCondDestPMF pU pX₁ W) hδ fun z hz ↦ ?_
  rw [toReal_cmacReducedDestJointPMF] at hz
  exact pos_bind_toReal_of_term (pU z.1.1) (fun u ↦ cmacEffDestChannel pX₁ W (u, z.1.2))
    (pos_of_mul_pos_right (pos_of_mul_pos_left hz ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    (pos_of_mul_pos_right hz (by positivity))

/-- Chebyshev lower-tail bound for failing the joint destination threshold set
`cmacDestJointThresholdSet`. -/
theorem chebyshev_not_cmacDestJointThresholdSet [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    {n : ℕ} (hn : 1 ≤ n) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) {δ : ℝ} (hδ : 0 < δ) :
    let I₀ := ∑ z : (Q × X₂) × U × Y,
      (cmacReducedDestJointPMF pQX₂ pU pX₁ W z).toReal * cmacDestJointInfoDensity pQX₂ pU pX₁ W z
    (∑ z : (Fin n → Q × X₂) × (Fin n → U) × (Fin n → Y),
      (cmacDestJointThresholdSet n pQX₂ pU pX₁ W ((n : ℝ) * (I₀ - δ)))ᶜ.indicator
        (fun z ↦ (cmacBlockDestJointPMF n pQX₂ pU pX₁ W z).toReal) z) ≤
      cmacDestJointInfoVariance pQX₂ pU pX₁ W / ((n : ℝ) * δ ^ 2) := by
  refine chebyshev_not_threshold_aux hn pQX₂ pU pX₁ W
    (fun _ ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) hδ fun z hz ↦ ?_
  rw [toReal_cmacReducedDestJointPMF] at hz
  have h01 := pos_of_mul_pos_left hz ENNReal.toReal_nonneg
  exact pos_bind_toReal_of_term pQX₂ (cmacCondDestPMF pU pX₁ W)
    (pos_of_mul_pos_left h01 ENNReal.toReal_nonneg)
    (pos_bind_toReal_of_term (pU z.1.1) (fun u ↦ cmacEffDestChannel pX₁ W (u, z.1.2))
      (pos_of_mul_pos_right h01 ENNReal.toReal_nonneg) (pos_of_mul_pos_right hz (by positivity)))

private lemma indicator_mul_le_exp_neg_mul {α : Type*} {S : Set α} {a : α} {τ c p q : ℝ}
    (hc : 0 ≤ c) (hq : 0 ≤ q) (himp : a ∈ S → Real.exp τ * p < q) :
    S.indicator (fun _ ↦ c * p) a ≤ Real.exp (-τ) * (c * q) := by
  have hexp_nn : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
  by_cases hmem : a ∈ S
  · rw [Set.indicator_of_mem hmem]
    have h1 := mul_le_mul_of_nonneg_left (himp hmem).le hexp_nn
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hc
    linarith
  · rw [Set.indicator_of_notMem hmem]; positivity

/-- Change-of-measure collision bound for `cmacDestCondThresholdSet` at fixed `qx₂`. -/
theorem cmacDestCondThresholdSet_prob_le [Fintype U] [Fintype Y] (n : ℕ)
    (pU : Q → PMF U) (pX₁ : U → PMF X₁) (W : CMACTransitionKernel X₁ X₂ Y Y₂)
    (qx₂ : Fin n → Q × X₂) (τ₁ : ℝ) :
    (∑ u : Fin n → U, ∑ y : Fin n → Y,
      (cmacDestCondThresholdSet n pU pX₁ W τ₁).indicator
        (fun _ ↦ (PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal *
          (PMF.pi (fun i ↦ cmacCondDestPMF pU pX₁ W (qx₂ i)) y).toReal)
        (qx₂, u, y)) ≤ Real.exp (-τ₁) := by
  calc _ ≤ ∑ u : Fin n → U, ∑ y : Fin n → Y,
        Real.exp (-τ₁) * ((PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal *
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u i, (qx₂ i).2)) y).toReal) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun y _ ↦
        indicator_mul_le_exp_neg_mul ENNReal.toReal_nonneg ENNReal.toReal_nonneg id
    _ = Real.exp (-τ₁) := by
      simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

/-- Change-of-measure collision bound for `cmacDestJointThresholdSet`. -/
theorem cmacDestJointThresholdSet_prob_le [Fintype Q] [Fintype X₂] [Fintype U] [Fintype Y]
    (n : ℕ) (pQX₂ : PMF (Q × X₂)) (pU : Q → PMF U) (pX₁ : U → PMF X₁)
    (W : CMACTransitionKernel X₁ X₂ Y Y₂) (τ₀ : ℝ) :
    (∑ qx₂ : Fin n → Q × X₂, ∑ u : Fin n → U, ∑ y : Fin n → Y,
      (cmacDestJointThresholdSet n pQX₂ pU pX₁ W τ₀).indicator
        (fun _ ↦ (PMF.pi (fun _ : Fin n ↦ pQX₂) qx₂).toReal *
          (PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal *
          (PMF.pi (fun _ : Fin n ↦ cmacDestOutputPMF pQX₂ pU pX₁ W) y).toReal)
        (qx₂, u, y)) ≤ Real.exp (-τ₀) := by
  calc _ ≤ ∑ qx₂ : Fin n → Q × X₂, ∑ u : Fin n → U, ∑ y : Fin n → Y,
        Real.exp (-τ₀) * (((PMF.pi (fun _ : Fin n ↦ pQX₂) qx₂).toReal *
          (PMF.pi (fun i ↦ pU (qx₂ i).1) u).toReal) *
          (PMF.pi (fun i ↦ cmacEffDestChannel pX₁ W (u i, (qx₂ i).2)) y).toReal) :=
      Finset.sum_le_sum fun qx₂ _ ↦ Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun y _ ↦
        indicator_mul_le_exp_neg_mul
          (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg id
    _ = Real.exp (-τ₀) := by
      simp only [← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

end BlockLawsAndConcentration

end PaperLib.InformationTheory
