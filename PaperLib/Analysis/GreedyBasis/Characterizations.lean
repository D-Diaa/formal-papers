module

public import PaperLib.Analysis.GreedyBasis.Truncation

/-!
# Characterizations of Greedy, Partially Greedy, and Semi-Greedy Bases in Quasi-Banach Spaces

Proves the structural characterizations of greedy-type Markushevich bases in quasi-Banach spaces
over `𝕜 ∈ {ℝ, ℂ}`: equivalent-norm transfer via `WithRenorm`, sign equivalence under
quasi-greediness, the Konyagin–Temlyakov and Albiac–Ansorena–Berná–Wojtaszczyk greedy
characterization, Berná's partially greedy characterization, and the semi-greedy Schauder
characterization with sharp quantitative `p`-Banach and Banach (`p = 1`) bounds.

## Main declarations

- `GreedyBasis.MarkushevichBasis.WithRenorm.isSchauder_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isUnconditional_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isQuasiGreedy_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isPartiallyGreedy_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isGreedy_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isSemiGreedy_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isSuperDemocratic_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isDemocratic_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isSuperConservative_iff`,
  `GreedyBasis.MarkushevichBasis.WithRenorm.isConservative_iff`
- `GreedyBasis.MarkushevichBasis.isDemocratic_iff_isSuperDemocratic_of_isQuasiGreedy`,
  `GreedyBasis.MarkushevichBasis.isConservative_iff_isSuperConservative_of_isQuasiGreedy`,
  `GreedyBasis.MarkushevichBasis.isGreedy_iff_isUnconditional_and_isSuperDemocratic`
- `GreedyBasis.MarkushevichBasis.IsSchauder.isPartiallyGreedy_iff`
- `GreedyBasis.MarkushevichBasis.IsStrongQuasiGreedyWith.isSemiGreedyWith_of_isSuperDemocraticWith`,
  `GreedyBasis.MarkushevichBasis.IsQuasiGreedyWith.isSemiGreedyWith_of_isSuperDemocraticWith`,
  `GreedyBasis.MarkushevichBasis.IsSchauderWith.isSuperDemocraticWith_of_isSemiGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsSchauderWith.isQuasiGreedyWith_of_isSemiGreedyWith`,
  `GreedyBasis.MarkushevichBasis.IsSchauderWith.isSuperDemocraticWith_of_isSemiGreedyWith_banach`,
  `GreedyBasis.MarkushevichBasis.IsSchauderWith.isQuasiGreedyWith_of_isSemiGreedyWith_banach`,
  `GreedyBasis.MarkushevichBasis.IsSchauder.isSemiGreedy_iff`
-/
public section
open Filter Finset Function Set
open scoped Topology ZeroAtInfty
namespace GreedyBasis
namespace MarkushevichBasis
/-! ### Section 1: Equivalent-norm transfer across `WithRenorm` -/
namespace WithRenorm
private def ofX {X : Type*} (N : X → ℝ) (x : X) : WithRenorm X N := x

private def toX {X : Type*} {N : X → ℝ} (x : WithRenorm X N) : X := x

private lemma bndP_iff {ι : Type*} {P : ι → Prop} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {f f' g g' : ι → ℝ} (hf : ∀ i, P i → c₁ * f i ≤ f' i ∧ f' i ≤ c₂ * f i)
    (hg : ∀ i, P i → c₁ * g i ≤ g' i ∧ g' i ≤ c₂ * g i) :
    (∃ C, 0 < C ∧ ∀ i, P i → f' i ≤ C * g' i) ↔ ∃ C, 0 < C ∧ ∀ i, P i → f i ≤ C * g i :=
  ⟨fun ⟨C, hC, h⟩ ↦ ⟨C * (c₂ / c₁), by positivity, fun i hi ↦ ((le_div_iff₀' hc₁).mpr
      ((hf i hi).1.trans ((h i hi).trans (mul_le_mul_of_nonneg_left (hg i hi).2 hC.le)))).trans_eq
      (by ring)⟩,
   fun ⟨C, hC, h⟩ ↦ ⟨C * (c₂ / c₁), by positivity, fun i hi ↦ ((hf i hi).2.trans
      (mul_le_mul_of_nonneg_left (h i hi) hc₂.le)).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ((le_div_iff₀' hc₁).mpr (hg i hi).1) hC.le) hc₂.le).trans_eq
      (by ring))⟩⟩

private lemma bnd2_iff {α X : Type*} {N : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {f g : α → X → ℝ} {f' g' : α → WithRenorm X N → ℝ}
    (hf : ∀ a x, c₁ * f a x ≤ f' a (ofX N x) ∧ f' a (ofX N x) ≤ c₂ * f a x)
    (hg : ∀ a x, c₁ * g a x ≤ g' a (ofX N x) ∧ g' a (ofX N x) ≤ c₂ * g a x) :
    (∃ C, 0 < C ∧ ∀ a x, f' a x ≤ C * g' a x) ↔ ∃ C, 0 < C ∧ ∀ a x, f a x ≤ C * g a x :=
  let h := bndP_iff (ι := α × X) (P := fun _ ↦ True) hc₁ hc₂ (f := fun p ↦ f p.1 p.2)
    (f' := fun p ↦ f' p.1 (ofX N p.2)) (g := fun p ↦ g p.1 p.2) (g' := fun p ↦ g' p.1 (ofX N p.2))
    (fun p _ ↦ hf p.1 p.2) (fun p _ ↦ hg p.1 p.2)
  ⟨fun ⟨C, hC, hd⟩ ↦ let ⟨D, hD, hle⟩ := h.mp ⟨C, hC, fun p _ ↦ hd p.1 (ofX N p.2)⟩
      ⟨D, hD, fun a x ↦ hle (a, x) trivial⟩,
   fun ⟨C, hC, hd⟩ ↦ let ⟨D, hD, hle⟩ := h.mpr ⟨C, hC, fun p _ ↦ hd p.1 p.2⟩
      ⟨D, hD, fun a x ↦ hle (a, toX x) trivial⟩⟩

private lemma norm_cmp {X : Type*} [Norm X] {N : X → ℝ} {c₁ c₂ : ℝ}
    (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖)
    (y : WithRenorm X N) (x : X) (heq : toX y = x) : c₁ * ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ c₂ * ‖x‖ := by
  rw [show ‖y‖ = N x from heq ▸ WithRenorm.norm_eq N y]; exact ⟨hlo x, hhi x⟩

private lemma sInf_cmp {ι : Type*} {P P' : ι → Prop} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {f f' : ι → ℝ} (hP : ∀ i, P i ↔ P' i) {i₀ : ι} (hi₀ : P i₀) (hnn : ∀ i, 0 ≤ f i)
    (hnn' : ∀ i, 0 ≤ f' i) (h : ∀ i, c₁ * f i ≤ f' i ∧ f' i ≤ c₂ * f i) :
    c₁ * sInf {r | ∃ i, P i ∧ r = f i} ≤ sInf {r | ∃ i, P' i ∧ r = f' i} ∧
      sInf {r | ∃ i, P' i ∧ r = f' i} ≤ c₂ * sInf {r | ∃ i, P i ∧ r = f i} := by
  have hb : BddBelow {r | ∃ i, P i ∧ r = f i} := ⟨0, fun _ ⟨i, _, hr⟩ ↦ hr ▸ hnn i⟩
  have hb' : BddBelow {r | ∃ i, P' i ∧ r = f' i} := ⟨0, fun _ ⟨i, _, hr⟩ ↦ hr ▸ hnn' i⟩
  exact ⟨le_csInf ⟨f' i₀, i₀, (hP i₀).mp hi₀, rfl⟩ fun _ ⟨i, hi', hr⟩ ↦
      hr ▸ (mul_le_mul_of_nonneg_left (csInf_le hb ⟨i, (hP i).mpr hi', rfl⟩) hc₁.le).trans (h i).1,
   (div_le_iff₀' hc₂).mp <| le_csInf ⟨f i₀, i₀, hi₀, rfl⟩ fun _ ⟨i, hi, hr⟩ ↦
      hr ▸ (div_le_iff₀' hc₂).mpr ((csInf_le hb' ⟨i, (hP i).mp hi, rfl⟩).trans (h i).2)⟩

section Core
variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X] {K K' c₁ c₂ : ℝ} {N : X → ℝ}
  (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (b : MarkushevichBasis 𝕜 X)
  (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hlo : ∀ x : X, c₁ * ‖x‖ ≤ N x) (hhi : ∀ x : X, N x ≤ c₂ * ‖x‖)

local notation "b'" => transferBasis N hX b hc₁ hc₂ hlo hhi

private lemma sigma_cmp (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') (m : ℕ)
    (x : X) : c₁ * b.sigmaError m x ≤ (b').sigmaError m (ofX N x) ∧
      (b').sigmaError m (ofX N x) ≤ c₂ * b.sigmaError m x := by
  rw [b.sigmaError_def, (b').sigmaError_def]
  simpa only [Prod.exists] using sInf_cmp (ι := Finset ℕ × (ℕ → 𝕜)) (P := fun p ↦ p.1.card = m)
    (P' := fun p ↦ p.1.card = m) hc₁ hc₂ (fun _ ↦ Iff.rfl) (i₀ := (Finset.range m, fun _ ↦ 0))
    (Finset.card_range m) (fun _ ↦ hX.norm_nonneg _) (fun _ ↦ hX'.norm_nonneg _)
    (f := fun p ↦ ‖x - ∑ n ∈ p.1, p.2 n • b n‖)
    (f' := fun p ↦ ‖ofX N x - ∑ n ∈ p.1, p.2 n • (b') n‖) fun _ ↦ norm_cmp hlo hhi _ _ rfl

private lemma greedySup_cmp {f f' : Finset ℕ → ℝ} (m : ℕ) (x : X)
    (hb : BddAbove {r | ∃ A, A.card = m ∧ b.IsGreedySet x A ∧ r = f A})
    (hb' : BddAbove {r | ∃ A, A.card = m ∧ (b').IsGreedySet (ofX N x) A ∧ r = f' A})
    (hcmp : ∀ A, c₁ * f A ≤ f' A ∧ f' A ≤ c₂ * f A) :
    c₁ * sSup {r | ∃ A, A.card = m ∧ b.IsGreedySet x A ∧ r = f A} ≤
      sSup {r | ∃ A, A.card = m ∧ (b').IsGreedySet (ofX N x) A ∧ r = f' A} ∧
    sSup {r | ∃ A, A.card = m ∧ (b').IsGreedySet (ofX N x) A ∧ r = f' A} ≤
      c₂ * sSup {r | ∃ A, A.card = m ∧ b.IsGreedySet x A ∧ r = f A} := by
  obtain ⟨A₀, hA₀c, hA₀g⟩ := b.exists_isGreedySet_card hX m x
  have hiff : ∀ A, b.IsGreedySet x A ↔ (b').IsGreedySet (ofX N x) A := fun A ↦
    (b.isGreedySet_iff x A).trans ((b').isGreedySet_iff (ofX N x) A).symm
  exact ⟨(le_div_iff₀' hc₁).mp <| csSup_le ⟨f A₀, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, hc, hg, hr⟩ ↦
      hr ▸ (le_div_iff₀' hc₁).mpr ((hcmp A).1.trans (le_csSup hb' ⟨A, hc, (hiff A).mp hg, rfl⟩)),
    csSup_le ⟨f' A₀, A₀, hA₀c, (hiff A₀).mp hA₀g, rfl⟩ fun _ ⟨A, hc, hg, hr⟩ ↦ hr ▸ (hcmp A).2.trans
      (mul_le_mul_of_nonneg_left (le_csSup hb ⟨A, hc, (hiff A).mpr hg, rfl⟩) hc₂.le)⟩

private lemma gamma_cmp (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') (m : ℕ)
    (x : X) : c₁ * b.gammaError m x ≤ (b').gammaError m (ofX N x) ∧
      (b').gammaError m (ofX N x) ≤ c₂ * b.gammaError m x :=
  b.gammaError_def m x ▸ (b').gammaError_def m (ofX N x) ▸
    greedySup_cmp hX b hc₁ hc₂ hlo hhi m x (b.bddAbove_gammaError_set hX m x)
      ((b').bddAbove_gammaError_set hX' m (ofX N x)) fun _ ↦
        norm_cmp hlo hhi _ _ (by rw [proj_def, proj_def]; rfl)

private lemma ind_rel_iff {ι : Type*} (P : ι → Prop) (A B : ι → Finset ℕ) (ε δ : ι → ℕ → 𝕜) :
    (∃ C, 0 < C ∧ ∀ i, P i →
      ‖(b').indicatorSum (ε i) (A i)‖ ≤ C * ‖(b').indicatorSum (δ i) (B i)‖) ↔
    ∃ C, 0 < C ∧ ∀ i, P i → ‖b.indicatorSum (ε i) (A i)‖ ≤ C * ‖b.indicatorSum (δ i) (B i)‖ :=
  bndP_iff hc₁ hc₂
    (fun _ _ ↦ norm_cmp hlo hhi _ _ (by rw [indicatorSum_def, indicatorSum_def]; rfl))
    (fun _ _ ↦ norm_cmp hlo hhi _ _ (by rw [indicatorSum_def, indicatorSum_def]; rfl))

theorem isSchauder_iff : (b').IsSchauder ↔ b.IsSchauder := by
  simpa only [MarkushevichBasis.isSchauder_iff, MarkushevichBasis.isSchauderWith_iff] using
    bnd2_iff hc₁ hc₂ (f := fun m x ↦ ‖b.partialSum m x‖) (f' := fun m x ↦ ‖(b').partialSum m x‖)
      (fun _ _ ↦ norm_cmp hlo hhi _ _ (by rw [partialSum_def, partialSum_def]; rfl))
      (fun (_ : ℕ) x ↦ norm_cmp hlo hhi (ofX N x) x rfl)

theorem isUnconditional_iff : (b').IsUnconditional ↔ b.IsUnconditional := by
  simpa only [MarkushevichBasis.isUnconditional_iff, MarkushevichBasis.isUnconditionalWith_iff]
    using bnd2_iff hc₁ hc₂ (f := fun A x ↦ ‖b.proj A x‖) (f' := fun A x ↦ ‖(b').proj A x‖)
      (fun _ _ ↦ norm_cmp hlo hhi _ _ (by rw [proj_def, proj_def]; rfl))
      (fun (_ : Finset ℕ) x ↦ norm_cmp hlo hhi (ofX N x) x rfl)

theorem isQuasiGreedy_iff (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') :
    (b').IsQuasiGreedy ↔ b.IsQuasiGreedy := by
  simpa only [MarkushevichBasis.isQuasiGreedy_iff, MarkushevichBasis.isQuasiGreedyWith_iff] using
    bnd2_iff hc₁ hc₂ (gamma_cmp hX b hc₁ hc₂ hlo hhi hX')
      (fun (_ : ℕ) x ↦ norm_cmp hlo hhi (ofX N x) x rfl)

theorem isPartiallyGreedy_iff (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') :
    (b').IsPartiallyGreedy ↔ b.IsPartiallyGreedy := by
  simpa only [MarkushevichBasis.isPartiallyGreedy_iff, MarkushevichBasis.isPartiallyGreedyWith_iff,
    betaError_def] using bnd2_iff hc₁ hc₂ (gamma_cmp hX b hc₁ hc₂ hlo hhi hX')
      (g := fun m x ↦ ‖x - b.partialSum m x‖) (g' := fun m x ↦ ‖x - (b').partialSum m x‖)
      (fun _ _ ↦ norm_cmp hlo hhi _ _ (by rw [partialSum_def, partialSum_def]; rfl))

theorem isGreedy_iff (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') :
    (b').IsGreedy ↔ b.IsGreedy := by
  simpa only [MarkushevichBasis.isGreedy_iff, MarkushevichBasis.isGreedyWith_iff] using
    bnd2_iff hc₁ hc₂ (gamma_cmp hX b hc₁ hc₂ hlo hhi hX') (sigma_cmp hX b hc₁ hc₂ hlo hhi hX')

theorem isSemiGreedy_iff (hX' : NormedSpace.IsQuasiNormedSpace 𝕜 (WithRenorm X N) K') :
    (b').IsSemiGreedy ↔ b.IsSemiGreedy := by
  simpa only [MarkushevichBasis.isSemiGreedy_iff, MarkushevichBasis.isSemiGreedyWith_iff] using
    bnd2_iff hc₁ hc₂ (fun m x ↦ b.thetaError_def m x ▸ (b').thetaError_def m (ofX N x) ▸
      greedySup_cmp hX b hc₁ hc₂ hlo hhi m x (b.bddAbove_thetaError_set hX m x)
        ((b').bddAbove_thetaError_set hX' m (ofX N x)) fun A ↦ by
          rw [b.distToSpan_def, (b').distToSpan_def]
          simpa only [true_and] using sInf_cmp (P := fun _ : ℕ → 𝕜 ↦ True) (P' := fun _ ↦ True)
            hc₁ hc₂ (fun _ ↦ Iff.rfl) (i₀ := fun _ ↦ 0) trivial (fun _ ↦ hX.norm_nonneg _)
            (fun _ ↦ hX'.norm_nonneg _) (f := fun c ↦ ‖x - ∑ n ∈ A, c n • b n‖)
            (f' := fun c ↦ ‖ofX N x - ∑ n ∈ A, c n • (b') n‖) fun _ ↦ norm_cmp hlo hhi _ _ rfl)
      (sigma_cmp hX b hc₁ hc₂ hlo hhi hX')

theorem isSuperDemocratic_iff : (b').IsSuperDemocratic ↔ b.IsSuperDemocratic := by
  simpa only [MarkushevichBasis.isSuperDemocratic_iff, MarkushevichBasis.isSuperDemocraticWith_iff,
    Prod.forall, and_imp] using ind_rel_iff hX b hc₁ hc₂ hlo hhi
      (ι := Finset ℕ × Finset ℕ × (ℕ → 𝕜) × (ℕ → 𝕜))
      (fun q ↦ q.1.card ≤ q.2.1.card ∧ IsUnitSignOn q.2.2.1 q.1 ∧ IsUnitSignOn q.2.2.2 q.2.1)
      (·.1) (·.2.1) (·.2.2.1) (·.2.2.2)

theorem isDemocratic_iff : (b').IsDemocratic ↔ b.IsDemocratic := by
  simpa only [MarkushevichBasis.isDemocratic_iff, MarkushevichBasis.isDemocraticWith_iff,
    Prod.forall, ← indicatorSum_const_one] using ind_rel_iff hX b hc₁ hc₂ hlo hhi
      (ι := Finset ℕ × Finset ℕ) (fun q ↦ q.1.card ≤ q.2.card) (·.1) (·.2) (fun _ _ ↦ 1)
      (fun _ _ ↦ 1)

theorem isSuperConservative_iff : (b').IsSuperConservative ↔ b.IsSuperConservative := by
  simpa only [MarkushevichBasis.isSuperConservative_iff,
    MarkushevichBasis.isSuperConservativeWith_iff, Prod.forall, and_imp] using
    ind_rel_iff hX b hc₁ hc₂ hlo hhi (ι := Finset ℕ × Finset ℕ × (ℕ → 𝕜) × (ℕ → 𝕜))
      (fun q ↦ q.1.card ≤ q.2.1.card ∧ FinsetLt q.1 q.2.1 ∧
        IsUnitSignOn q.2.2.1 q.1 ∧ IsUnitSignOn q.2.2.2 q.2.1) (·.1) (·.2.1) (·.2.2.1) (·.2.2.2)

theorem isConservative_iff : (b').IsConservative ↔ b.IsConservative := by
  simpa only [MarkushevichBasis.isConservative_iff, MarkushevichBasis.isConservativeWith_iff,
    Prod.forall, and_imp, ← indicatorSum_const_one] using ind_rel_iff hX b hc₁ hc₂ hlo hhi
      (ι := Finset ℕ × Finset ℕ) (fun q ↦ q.1.card ≤ q.2.card ∧ FinsetLt q.1 q.2)
      (·.1) (·.2) (fun _ _ ↦ 1) (fun _ _ ↦ 1)
end Core
end WithRenorm

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [Norm X]
  [UniformSpace X] [Bornology X]

private lemma eq_of_coord_eq (b : MarkushevichBasis 𝕜 X) {x y : X}
    (h : ∀ n, b.coord n x = b.coord n y) : x = y :=
  sub_eq_zero.mp (b.total (x - y) fun n ↦ by rw [map_sub, h n, sub_self])

private lemma coord_ind (b : MarkushevichBasis 𝕜 X) (ε : ℕ → 𝕜) (A : Finset ℕ) (n : ℕ)
    [Decidable (n ∈ A)] : b.coord n (b.indicatorSum ε A) = if n ∈ A then ε n else 0 := by
  classical rw [indicatorSum_def, b.coord_sum]; convert rfl

private lemma coord_uind (b : MarkushevichBasis 𝕜 X) (A : Finset ℕ) (n : ℕ) [Decidable (n ∈ A)] :
    b.coord n (b.unsignedIndicatorSum A) = if n ∈ A then 1 else 0 :=
  b.indicatorSum_const_one A ▸ coord_ind b _ A n

private lemma coord_proj (b : MarkushevichBasis 𝕜 X) (A : Finset ℕ) (x : X) (n : ℕ)
    [Decidable (n ∈ A)] : b.coord n (b.proj A x) = if n ∈ A then b.coord n x else 0 := by
  classical rw [proj_def, b.coord_sum]; convert rfl

private lemma coord_pSum (b : MarkushevichBasis 𝕜 X) (m : ℕ) (x : X) (n : ℕ) :
    b.coord n (b.partialSum m x) = if n < m then b.coord n x else 0 := by
  classical simp only [partialSum_def, b.coord_sum, Finset.mem_range]

private lemma le_gammaError {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {m : ℕ} {x : X} {A : Finset ℕ}
    (hAc : A.card = m) (hAg : b.IsGreedySet x A) : ‖x - b.proj A x‖ ≤ b.gammaError m x :=
  b.gammaError_def m x ▸ le_csSup (b.bddAbove_gammaError_set hX m x) ⟨A, hAc, hAg, rfl⟩

private lemma greedySup_le_of {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {m : ℕ} {x : X} {M : ℝ} {f : Finset ℕ → ℝ}
    (h : ∀ A : Finset ℕ, A.card = m → b.IsGreedySet x A → f A ≤ M) :
    sSup {r | ∃ A, A.card = m ∧ b.IsGreedySet x A ∧ r = f A} ≤ M :=
  let ⟨A₀, hA₀c, hA₀g⟩ := b.exists_isGreedySet_card hX m x
  csSup_le ⟨_, A₀, hA₀c, hA₀g, rfl⟩ fun _ ⟨A, hAc, hAg, hr⟩ ↦ hr ▸ h A hAc hAg

private lemma gammaError_le_of {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {m : ℕ} {x : X} {M : ℝ}
    (h : ∀ A : Finset ℕ, A.card = m → b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ M) :
    b.gammaError m x ≤ M := b.gammaError_def m x ▸ greedySup_le_of hX h

private lemma thetaError_le_of {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {m : ℕ} {x : X} {M : ℝ}
    (h : ∀ A : Finset ℕ, A.card = m → b.IsGreedySet x A → b.distToSpan A x ≤ M) :
    b.thetaError m x ≤ M := b.thetaError_def m x ▸ greedySup_le_of hX h

private lemma le_mul_sigmaError {b : MarkushevichBasis 𝕜 X} {C : ℝ} (hC : 0 < C) {m : ℕ} {x : X}
    {lhs : ℝ} (h : ∀ (B : Finset ℕ) (c : ℕ → 𝕜), B.card = m → lhs ≤ C * ‖x - ∑ n ∈ B, c n • b n‖) :
    lhs ≤ C * b.sigmaError m x := by
  rw [← div_le_iff₀' hC, sigmaError_def]
  exact le_csInf ⟨‖x‖, Finset.range m, fun _ ↦ 0, Finset.card_range m, by simp⟩
    fun _ ⟨B, c, hBc, hr⟩ ↦ hr ▸ (div_le_iff₀' hC).mpr (h B c hBc)

private lemma sigmaError_le {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) {m : ℕ} {x : X} (A : Finset ℕ) (c : ℕ → 𝕜)
    (hAc : A.card = m) : b.sigmaError m x ≤ ‖x - ∑ n ∈ A, c n • b n‖ :=
  b.sigmaError_def m x ▸ csInf_le ⟨0, fun _ ⟨_, _, _, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨A, c, hAc, rfl⟩

private lemma semiGreedy_step {b : MarkushevichBasis 𝕜 X} {K K₁ C_sg M : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hK₁ : 0 < K₁) (hsg : b.IsSemiGreedyWith C_sg)
    {m : ℕ} {S : Finset ℕ} {v u : X} (hSc : S.card = m) (hSg : b.IsGreedySet v S)
    (hσ : b.sigmaError m v ≤ M) (hd : ∀ c : ℕ → 𝕜, ‖u‖ ≤ K₁ * ‖v - ∑ n ∈ S, c n • b n‖) :
    ‖u‖ ≤ K₁ * C_sg * M := by
  obtain ⟨hsg0, hsg_le⟩ := (b.isSemiGreedyWith_iff C_sg).mp hsg
  have h1 : ‖u‖ ≤ K₁ * b.distToSpan S v := by
    rw [← div_le_iff₀' hK₁, distToSpan_def]
    exact le_csInf ⟨‖v‖, fun _ ↦ 0, by simp⟩ fun _ ⟨c, hr⟩ ↦ hr ▸ (div_le_iff₀' hK₁).mpr (hd c)
  exact (h1.trans (mul_le_mul_of_nonneg_left
    ((b.thetaError_def m v ▸ le_csSup (b.bddAbove_thetaError_set hX m v) ⟨S, hSc, hSg, rfl⟩).trans
      ((hsg_le m v).trans (mul_le_mul_of_nonneg_left hσ hsg0.le))) hK₁.le)).trans_eq (by ring)

private lemma inf_mul_indicatorSum_eq {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (x : X) {S : Finset ℕ} (hS : S.Nonempty) :
    S.inf' hS (fun n ↦ ‖b.coord n x‖) * ‖b.indicatorSum (fun n ↦ unitSign (b.coord n x)) S‖ =
      ‖b.restrictedTruncation x S‖ := by
  rw [b.restrictedTruncation_of_nonempty x hS, hX.norm_smul, RCLike.norm_ofReal,
    abs_of_nonneg ((Finset.le_inf'_iff hS _).mpr fun _ _ ↦ norm_nonneg _)]

private lemma card_sdiff_eq {A B : Finset ℕ} (h : A.card = B.card) :
    (B \ A).card = (A \ B).card := by
  classical have := Finset.card_sdiff_add_card_inter B A
  have := Finset.card_sdiff_add_card_inter A B; rw [Finset.inter_comm] at this; omega

private lemma norm_proj_le_of_coord_le {b : MarkushevichBasis 𝕜 X} {K p μ M : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hμ : 0 ≤ μ) (S : Finset ℕ) (x : X) (hcoord : ∀ n ∈ S, ‖b.coord n x‖ ≤ μ)
    (hind : ∀ ε : ℕ → 𝕜, IsUnitSignOn ε S → ‖b.indicatorSum ε S‖ ≤ M) :
    ‖b.proj S x‖ ≤ NormedSpace.pConvexityConst p * μ * M := by
  rcases eq_or_lt_of_le hμ with rfl | hμp
  · rw [show b.proj S x = 0 from b.proj_def S x ▸ Finset.sum_eq_zero fun n hn ↦ by
      rw [norm_eq_zero.mp (le_antisymm (hcoord n hn) (norm_nonneg _)), zero_smul],
      hX.norm_zero, mul_zero, zero_mul]
  rw [show b.proj S x = ((μ : ℝ) : 𝕜) • ∑ n ∈ S, (((μ : ℝ) : 𝕜)⁻¹ * b.coord n x) • b n from by
      rw [proj_def, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by
        rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (RCLike.ofReal_ne_zero.mpr hμp.ne'), one_mul],
    hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hμp]
  exact (mul_le_mul_of_nonneg_left (hp.norm_sum_smul_le_of_norm_le_one hX.isQuasiNorm S
    (fun n ↦ b n) (fun n ↦ ((μ : ℝ) : 𝕜)⁻¹ * b.coord n x)
    (fun n hn ↦ by
      rw [norm_mul, norm_inv, RCLike.norm_ofReal, abs_of_pos hμp, inv_mul_le_iff₀ hμp, mul_one]
      exact hcoord n hn)
    (fun ε hε ↦ by rw [← b.indicatorSum_def]; exact hind ε ((isUnitSignOn_iff _ _).mpr hε)))
    hμp.le).trans_eq (by ring)

private lemma isGreedySet_ind_add_u {b : MarkushevichBasis 𝕜 X} {A D : Finset ℕ} {ε : ℕ → 𝕜}
    (hDA : Disjoint D A) (hε : IsUnitSignOn ε A) :
    b.IsGreedySet (b.indicatorSum ε A + b.unsignedIndicatorSum D) D := by
  classical refine (b.isGreedySet_iff _ D).mpr fun n hn k hk ↦ ?_
  simp only [map_add, coord_ind, coord_uind, ite_eq_left hn, ite_eq_right hk,
    ite_eq_right (Finset.disjoint_left.mp hDA hn), zero_add, add_zero, norm_one]
  split_ifs with hkA; · exact ((isUnitSignOn_iff _ _).mp hε k hkA).le
  · simp

private lemma isGreedySet_u_add_ind {b : MarkushevichBasis 𝕜 X} {B D : Finset ℕ} {δ : ℕ → 𝕜}
    (hDB : Disjoint D B) (hδ : IsUnitSignOn δ B) :
    b.IsGreedySet (b.unsignedIndicatorSum D + b.indicatorSum δ B) B := by
  classical refine (b.isGreedySet_iff _ B).mpr fun n hn k hk ↦ ?_
  simp only [map_add, coord_ind, coord_uind, ite_eq_left hn, ite_eq_right hk,
    ite_eq_right (Finset.disjoint_right.mp hDB hn), zero_add, add_zero,
    (isUnitSignOn_iff _ _).mp hδ n hn]
  split_ifs <;> simp

private lemma aoki_bounds {K : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    0 < (4 : ℝ) ^ (-(1 / NormedSpace.aokiRolewiczExponent K)) ∧
    (∀ x : X, (4 : ℝ) ^ (-(1 / NormedSpace.aokiRolewiczExponent K)) * ‖x‖ ≤
      WithRenorm.aokiRolewiczNorm (X := X) K x) ∧
    (∀ x : X, WithRenorm.aokiRolewiczNorm (X := X) K x ≤ 1 * ‖x‖) :=
  ⟨by positivity, fun x ↦ hX.isQuasiNorm.le_pNormRenorm x,
   fun x ↦ by simpa only [one_mul] using hX.isQuasiNorm.pNormRenorm_le x⟩

private lemma norm_sub_le_mul_of_le {K C : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    {x y : X} (hy : ‖y‖ ≤ C * ‖x‖) : ‖x - y‖ ≤ K * (1 + C) * ‖x‖ := by
  rw [sub_eq_add_neg]
  have hle : ‖x‖ + ‖-y‖ ≤ ‖x‖ + C * ‖x‖ := by rw [hX.norm_neg]; exact add_le_add le_rfl hy
  exact (hX.norm_add_le x (-y)).trans
    ((mul_le_mul_of_nonneg_left hle (zero_le_one.trans hX.one_le)).trans_eq (by ring))

private lemma partialSum_sub_span_eq {b : MarkushevichBasis 𝕜 X} {N : ℕ} {S : Finset ℕ} {u : X}
    (hu : ∀ i, N ≤ i → b.coord i u = 0) (hS : ∀ n ∈ S, N ≤ n) (c : ℕ → 𝕜) (t : 𝕜) :
    b.partialSum N ((u + t • b.unsignedIndicatorSum S) - ∑ n ∈ S, c n • b n) = u := by
  classical refine eq_of_coord_eq b fun i ↦ ?_
  rw [coord_pSum, map_sub, map_add, map_smul, coord_uind, b.coord_sum]
  by_cases hiN : i < N
  · simp [hiN, show i ∉ S from fun h ↦ Nat.not_le_of_lt hiN (hS i h)]
  · simp [hiN, hu i (by omega)]

private lemma tail_sub_span_eq {b : MarkushevichBasis 𝕜 X} {N : ℕ} {A S : Finset ℕ} {u : X}
    (hu : ∀ i, N ≤ i → b.coord i u = 0) (hA : ∀ a ∈ A, a < N) (hS : ∀ n ∈ S, N ≤ n)
    (c : ℕ → 𝕜) (t : 𝕜) :
    ((u + t • b.unsignedIndicatorSum S) - ∑ n ∈ A, c n • b n) -
      b.partialSum N ((u + t • b.unsignedIndicatorSum S) - ∑ n ∈ A, c n • b n) =
      t • b.unsignedIndicatorSum S := by
  classical refine eq_of_coord_eq b fun i ↦ ?_
  rw [map_sub, coord_pSum, map_sub, map_add, map_smul, coord_uind, b.coord_sum]
  by_cases hiN : i < N
  · simp [hiN, show i ∉ S from fun h ↦ Nat.not_le_of_lt hiN (hS i h)]
  · simp [hiN, show i ∉ A from fun h ↦ hiN (hA i h), hu i (by omega)]

private lemma add_rpow_norm_le {K p a b_c A : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (hp : NormedSpace.IsPSubadditiveNorm X p) (ha : 0 ≤ a) (hb : 0 ≤ b_c) (hA : 0 ≤ A)
    {u v : X} (hu : ‖u‖ ≤ a * A) (hv : ‖v‖ ≤ b_c * A) :
    ‖u + v‖ ≤ (a ^ p + b_c ^ p) ^ (1 / p) * A := by
  have h := (hp.norm_add_rpow_le u v).trans (add_le_add
    (Real.rpow_le_rpow (hX.norm_nonneg _) hu hp.pos.le)
    (Real.rpow_le_rpow (hX.norm_nonneg _) hv hp.pos.le))
  rw [Real.mul_rpow ha hA, Real.mul_rpow hb hA, ← add_mul] at h
  have hr := Real.rpow_le_rpow (Real.rpow_nonneg (hX.norm_nonneg _) p) h (one_div_pos.mpr hp.pos).le
  rwa [← Real.rpow_mul (hX.norm_nonneg _), mul_one_div_cancel hp.pos.ne', Real.rpow_one,
    Real.mul_rpow (add_nonneg (Real.rpow_nonneg ha p) (Real.rpow_nonneg hb p))
      (Real.rpow_nonneg hA p), ← Real.rpow_mul hA, mul_one_div_cancel hp.pos.ne', Real.rpow_one]
    at hr

private lemma exists_disjoint_above (A B : Finset ℕ) :
    ∃ (N : ℕ) (C : Finset ℕ), C.card = A.card ∧ (∀ a ∈ A, a < N) ∧ (∀ n ∈ B, n < N) ∧
      (∀ c ∈ C, N ≤ c) ∧ Disjoint C A ∧ Disjoint C B := by
  classical let N : ℕ := (A ∪ B).sup id + 1
  have hlt : ∀ x ∈ A ∪ B, x < N := fun x hx ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hx)
  exact ⟨N, Finset.Ico N (N + A.card), by simp, fun a ha ↦ hlt a (Finset.mem_union_left B ha),
    fun n hn ↦ hlt n (Finset.mem_union_right A hn), fun c hc ↦ (Finset.mem_Ico.mp hc).1,
    Finset.disjoint_left.mpr fun c hc ha ↦ Nat.not_le_of_lt (hlt c (Finset.mem_union_left B ha))
      (Finset.mem_Ico.mp hc).1,
    Finset.disjoint_left.mpr fun c hc hb ↦ Nat.not_le_of_lt (hlt c (Finset.mem_union_right A hb))
      (Finset.mem_Ico.mp hc).1⟩

/-! ### Section 2: Sign equivalence under quasi-greediness and Konyagin–Temlyakov theorem -/
section SignAndGreedy
private lemma norm_sum_smul_le_four_rpow {K p M : ℝ} (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K)
    (hp : NormedSpace.IsPSubadditiveNorm X p) (hM0 : 0 ≤ M) (S : Finset ℕ) (x : ℕ → X) (d : ℕ → 𝕜)
    (hd : ∀ n ∈ S, ‖d n‖ ≤ 1) (hsub : ∀ F ⊆ S, ‖∑ n ∈ F, x n‖ ≤ M) :
    ‖∑ n ∈ S, d n • x n‖ ≤ (4 : ℝ) ^ (1 / p) * NormedSpace.pConvexityConst p * M := by
  set B : ℝ := NormedSpace.pConvexityConst p * M
  have hB0 : 0 ≤ B := mul_nonneg (NormedSpace.pConvexityConst_pos hp.pos).le hM0
  have hreal : ∀ f : ℕ → ℝ, (∀ n ∈ S, |f n| ≤ 1) →
      ‖∑ n ∈ S, ((f n : ℝ) : 𝕜) • x n‖ ≤ (2 : ℝ) ^ (1 / p) * B := fun f hf ↦ by
    rw [show ∑ n ∈ S, ((f n : ℝ) : 𝕜) • x n = (∑ n ∈ S, ((max (f n) 0 : ℝ) : 𝕜) • x n) +
        (-(∑ n ∈ S, ((max (-f n) 0 : ℝ) : 𝕜) • x n)) by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← neg_smul, ← add_smul, ← sub_eq_add_neg, ← RCLike.ofReal_sub]; congr 2
      rcases le_total 0 (f n) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]]
    have hb := fun g (hg : ∀ n ∈ S, g n ∈ Set.Icc (0 : ℝ) 1) ↦
      (hp.norm_sum_smul_le_of_mem_Icc hX.isQuasiNorm S x g hg hsub).trans_eq (one_mul B).symm
    have h1 := hb (fun n ↦ max (f n) 0) fun n hn ↦
      ⟨le_max_right _ _, max_le ((le_abs_self _).trans (hf n hn)) zero_le_one⟩
    have h2 : ‖-(∑ n ∈ S, ((max (-f n) 0 : ℝ) : 𝕜) • x n)‖ ≤ 1 * B := (hX.norm_neg _).symm ▸
      hb (fun n ↦ max (-f n) 0) fun n hn ↦
        ⟨le_max_right _ _, max_le ((neg_le_abs _).trans (hf n hn)) zero_le_one⟩
    simpa only [Real.one_rpow, one_add_one_eq_two] using
      add_rpow_norm_le hX hp zero_le_one zero_le_one hB0 h1 h2
  rw [show ∑ n ∈ S, d n • x n = (∑ n ∈ S, ((RCLike.re (d n) : ℝ) : 𝕜) • x n) +
      (RCLike.I : 𝕜) • (∑ n ∈ S, ((RCLike.im (d n) : ℝ) : 𝕜) • x n) by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [smul_smul, ← add_smul, mul_comm (RCLike.I : 𝕜), RCLike.re_add_im]]
  have him : ‖(RCLike.I : 𝕜) • ∑ n ∈ S, ((RCLike.im (d n) : ℝ) : 𝕜) • x n‖ ≤
      (2 : ℝ) ^ (1 / p) * B := by
    rw [hX.norm_smul]
    exact ((mul_le_mul_of_nonneg_right (by rw [RCLike.norm_I]; split_ifs <;> norm_num)
      (hX.norm_nonneg _)).trans_eq (one_mul _)).trans
      (hreal _ fun n hn ↦ (RCLike.abs_im_le_norm _).trans (hd n hn))
  have hres := add_rpow_norm_le hX hp (by positivity) (by positivity) hB0
    (hreal _ fun n hn ↦ (RCLike.abs_re_le_norm _).trans (hd n hn)) him
  rwa [← Real.rpow_mul zero_le_two, one_div_mul_cancel hp.pos.ne', Real.rpow_one,
    show (2 : ℝ) + 2 = 4 by norm_num, ← mul_assoc] at hres

private lemma sign_change_of_isQuasiGreedy {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy) :
    ∃ S, 0 < S ∧ ∀ (A : Finset ℕ) (ε δ : ℕ → 𝕜),
      IsUnitSignOn ε A → IsUnitSignOn δ A → ‖b.indicatorSum ε A‖ ≤ S * ‖b.indicatorSum δ A‖ := by
  classical obtain ⟨hc₁, hlo, hhi⟩ := aoki_bounds hX
  let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
  let hp' := WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX
  let b' := WithRenorm.transferBasis _ hX b hc₁ one_pos hlo hhi
  obtain ⟨C_q, hCq⟩ := b'.isQuasiGreedy_iff.mp
    ((WithRenorm.isQuasiGreedy_iff hX b hc₁ one_pos hlo hhi hX').mpr hq)
  have hCq0 : 0 < C_q := ((b'.isQuasiGreedyWith_iff C_q).mp hCq).1
  set S' : ℝ := (4 : ℝ) ^ (1 / NormedSpace.aokiRolewiczExponent K) *
    NormedSpace.pConvexityConst (NormedSpace.aokiRolewiczExponent K) * C_q
  have hS'0 : 0 < S' :=
    mul_pos (mul_pos (by positivity) (NormedSpace.pConvexityConst_pos hp'.pos)) hCq0
  refine ⟨S' / (4 : ℝ) ^ (-(1 / NormedSpace.aokiRolewiczExponent K)), div_pos hS'0 hc₁,
    fun A ε δ hε hδ ↦ ?_⟩
  have hε' := (isUnitSignOn_iff ε A).mp hε; have hδ' := (isUnitSignOn_iff δ A).mp hδ
  have hrew : b'.indicatorSum ε A = ∑ n ∈ A, (ε n * (δ n)⁻¹) • (δ n • b' n) :=
    b'.indicatorSum_def ε A ▸ Finset.sum_congr rfl fun n hn ↦ by
      rw [smul_smul, mul_assoc,
        inv_mul_cancel₀ (norm_pos_iff.mp (by rw [hδ' n hn]; exact zero_lt_one)), mul_one]
  have hsub : ∀ F ⊆ A, ‖∑ n ∈ F, δ n • b' n‖ ≤ C_q * ‖b'.indicatorSum δ A‖ := fun F hFA ↦ by
    rw [show ∑ n ∈ F, δ n • b' n = b'.indicatorSum δ A - b'.proj (A \ F) (b'.indicatorSum δ A) by
      rw [b'.proj_indicatorSum, Finset.inter_eq_left.mpr Finset.sdiff_subset]
      simp only [indicatorSum_def]; rw [← Finset.sum_sdiff hFA, add_sub_cancel_left]]
    exact hCq.norm_sub_proj_le hX' _ <| (b'.isGreedySet_iff _ _).mpr fun n hn k _ ↦ by
      rw [coord_ind, coord_ind, ite_eq_left (Finset.mem_sdiff.mp hn).1,
        hδ' n (Finset.mem_sdiff.mp hn).1]; split_ifs with hkA; · rw [hδ' k hkA]
      · simp
  have h := hrew ▸ norm_sum_smul_le_four_rpow hX' hp' (mul_nonneg hCq0.le (hX'.norm_nonneg _)) A
    (fun n ↦ δ n • b' n) (fun n ↦ ε n * (δ n)⁻¹)
    (fun n hn ↦ by rw [norm_mul, norm_inv, hε' n hn, hδ' n hn, inv_one, mul_one]) hsub
  have hcA := (WithRenorm.norm_cmp hlo hhi (b'.indicatorSum ε A) (b.indicatorSum ε A)
    (by rw [indicatorSum_def, indicatorSum_def]; rfl)).1
  have hcB := (WithRenorm.norm_cmp hlo hhi (b'.indicatorSum δ A) (b.indicatorSum δ A)
    (by rw [indicatorSum_def, indicatorSum_def]; rfl)).2
  rw [← mul_assoc] at h; rw [one_mul] at hcB
  exact ((le_div_iff₀' hc₁).mpr
    (hcA.trans (h.trans (mul_le_mul_of_nonneg_left hcB hS'0.le)))).trans_eq (by ring)

private lemma super_of_unsigned_of_isQuasiGreedy {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy)
    (P : Finset ℕ → Finset ℕ → Prop) :
    (∃ C, 0 < C ∧ ∀ A B, P A B → ‖b.unsignedIndicatorSum A‖ ≤ C * ‖b.unsignedIndicatorSum B‖) →
    ∃ C, 0 < C ∧ ∀ A B ε δ, P A B → IsUnitSignOn ε A → IsUnitSignOn δ B →
      ‖b.indicatorSum ε A‖ ≤ C * ‖b.indicatorSum δ B‖ := fun ⟨C, hC0, hC⟩ ↦ by
  obtain ⟨S, hS0, hS⟩ := sign_change_of_isQuasiGreedy hX hq
  refine ⟨S * C * S, by positivity, fun A B ε δ hP hε hδ ↦ ?_⟩
  have h1 := b.indicatorSum_const_one A ▸
    hS A ε (fun _ ↦ 1) hε (isUnitSign_const_one.isUnitSignOn A)
  have h3 := b.indicatorSum_const_one B ▸
    hS B (fun _ ↦ 1) δ (isUnitSign_const_one.isUnitSignOn B) hδ
  exact (h1.trans (mul_le_mul_of_nonneg_left (hC A B hP) hS0.le)).trans
    ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 hC0.le) hS0.le).trans_eq (by ring))

/-- For a quasi-greedy basis in any quasi-Banach space, democracy is equivalent to
super-democracy. -/
theorem isDemocratic_iff_isSuperDemocratic_of_isQuasiGreedy {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy) :
    b.IsDemocratic ↔ b.IsSuperDemocratic :=
  ⟨fun hd ↦ by
      simp only [b.isSuperDemocratic_iff, b.isSuperDemocraticWith_iff]
      exact super_of_unsigned_of_isQuasiGreedy hX hq (fun A B ↦ A.card ≤ B.card)
        (by simpa only [b.isDemocratic_iff, b.isDemocraticWith_iff] using hd),
   fun h ↦ let ⟨C, hC⟩ := b.isSuperDemocratic_iff.mp h
      b.isDemocratic_iff.mpr ⟨C, hC.isDemocraticWith⟩⟩

/-- For a quasi-greedy basis in any quasi-Banach space, conservativeness is equivalent to
super-conservativeness. -/
theorem isConservative_iff_isSuperConservative_of_isQuasiGreedy {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hq : b.IsQuasiGreedy) :
    b.IsConservative ↔ b.IsSuperConservative :=
  ⟨fun hc ↦ by
      obtain ⟨C, hC0, hC⟩ := super_of_unsigned_of_isQuasiGreedy hX hq
        (fun A B ↦ A.card ≤ B.card ∧ FinsetLt A B)
        (by simpa only [b.isConservative_iff, b.isConservativeWith_iff, ← and_imp] using hc)
      exact b.isSuperConservative_iff.mpr ⟨C, (b.isSuperConservativeWith_iff C).mpr
        ⟨hC0, fun A B ε δ h1 h2 ↦ hC A B ε δ ⟨h1, h2⟩⟩⟩,
   fun h ↦ let ⟨C, hC⟩ := b.isSuperConservative_iff.mp h
      b.isConservative_iff.mpr ⟨C, hC.isConservativeWith⟩⟩

private lemma exists_initial_subset_of_card_le {B : Finset ℕ} {k : ℕ} (hk : k ≤ B.card) :
    ∃ (B₀ : Finset ℕ) (N : ℕ), B₀ ⊆ B ∧ B₀.card = k ∧ Finset.range N ∩ B = B₀ := by
  classical obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing k with
  | zero => exact ⟨B, B.sup id + 1, Finset.Subset.rfl, by omega, Finset.inter_eq_right.mpr
      fun a ha ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) ha))⟩
  | succ d ih =>
    obtain ⟨B₁, N, hB₁B, hB₁c, hB₁N⟩ := ih (k := k + 1) (by omega) (by omega)
    have hne : B₁.Nonempty := Finset.card_pos.mp (by omega)
    let M : ℕ := B₁.max' hne; have hMB₁ : M ∈ B₁ := Finset.max'_mem B₁ hne
    refine ⟨B₁.erase M, M, (Finset.erase_subset M B₁).trans hB₁B,
      by rw [Finset.card_erase_of_mem hMB₁, hB₁c]; omega, ?_⟩
    ext a; simp only [Finset.mem_inter, Finset.mem_range, Finset.mem_erase]
    refine ⟨fun ⟨haM, haB⟩ ↦ ?_, fun ⟨hane, haB₁⟩ ↦
      ⟨lt_of_le_of_ne (Finset.le_max' B₁ a haB₁) hane, hB₁B haB₁⟩⟩
    have hMN : M < N := Finset.mem_range.mp (Finset.mem_inter.mp (hB₁N ▸ hMB₁)).1
    exact ⟨haM.ne, hB₁N ▸ Finset.mem_inter.mpr ⟨Finset.mem_range.mpr (haM.trans hMN), haB⟩⟩

private theorem isGreedy_pBanach {b : MarkushevichBasis 𝕜 X} {K p K_u C_sd : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hu : b.IsUnconditionalWith K_u) (hsd : b.IsSuperDemocraticWith C_sd) : b.IsGreedy := by
  classical
  obtain ⟨hKu0, hKu_le⟩ := (b.isUnconditionalWith_iff K_u).mp hu
  obtain ⟨hCsd0, hCsd_le⟩ := (b.isSuperDemocraticWith_iff C_sd).mp hsd
  set K_c : ℝ := (1 + K_u ^ p) ^ (1 / p)
  set M_c : ℝ := NormedSpace.pConvexityConst p * C_sd *
    ((4 : ℝ) ^ (1 / p) * NormedSpace.pConvexityConst p * K_u)
  set C_g : ℝ := (K_c ^ p + M_c ^ p) ^ (1 / p)
  have hMc0 : 0 < M_c := mul_pos (mul_pos (NormedSpace.pConvexityConst_pos hp.pos) hCsd0)
    (mul_pos (mul_pos (by positivity) (NormedSpace.pConvexityConst_pos hp.pos)) hKu0)
  have hCg0 : 0 < C_g := by positivity
  refine b.isGreedy_iff.mpr ⟨C_g, (b.isGreedyWith_iff C_g).mpr ⟨hCg0, fun m x ↦
    gammaError_le_of hX fun A hAc hAg ↦ le_mul_sigmaError hCg0 fun B c hBc ↦ ?_⟩⟩
  let z : X := ∑ n ∈ B, c n • b n; have hAg' := (b.isGreedySet_iff x A).mp hAg
  rw [show x - b.proj A x = ((x - z) - b.proj (A ∪ B) (x - z)) + b.proj (B \ A) x from
    eq_of_coord_eq b fun i ↦ by
      simp only [map_sub, map_add, coord_proj, z, b.coord_sum]
      by_cases hiA : i ∈ A <;> by_cases hiB : i ∈ B <;> simp [hiA, hiB, Finset.mem_sdiff]]
  refine add_rpow_norm_le hX hp (by positivity) hMc0.le (hX.norm_nonneg _)
    (hp.norm_sub_le_rpow_of_le hX.norm_neg hKu0.le (hKu_le (A ∪ B) (x - z))) ?_
  by_cases hBA : (B \ A).Nonempty
  · set α : ℝ := (B \ A).sup' hBA (fun n ↦ ‖b.coord n x‖)
    have hα_nn : 0 ≤ α := (norm_nonneg _).trans
      (Finset.le_sup' (fun n ↦ ‖b.coord n x‖) hBA.choose_spec)
    have hAB_ge : ∀ k ∈ A \ B, α ≤ ‖b.coord k (x - z)‖ := fun k hk ↦ by
      rw [map_sub, b.coord_sum, ite_eq_right (Finset.mem_sdiff.mp hk).2, sub_zero]
      exact Finset.sup'_le hBA _ fun n hn ↦
        hAg' k (Finset.mem_sdiff.mp hk).1 n (Finset.mem_sdiff.mp hn).2
    have hAB1 : α * ‖b.indicatorSum (fun _ ↦ 1) (A \ B)‖ ≤
        ((4 : ℝ) ^ (1 / p) * NormedSpace.pConvexityConst p * K_u) * ‖x - z‖ := by
      rcases eq_or_lt_of_le hα_nn with hα0 | hα_pos
      · rw [← hα0, zero_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (NormedSpace.pConvexityConst_pos hp.pos).le) hKu0.le) (hX.norm_nonneg _)
      rw [show α * ‖b.indicatorSum (fun _ ↦ 1) (A \ B)‖ =
          ‖∑ n ∈ A \ B, (((α : ℝ) : 𝕜) * (b.coord n (x - z))⁻¹) • (b.coord n (x - z) • b n)‖ by
        rw [show α * ‖b.indicatorSum (fun _ ↦ 1) (A \ B)‖ =
          ‖((α : ℝ) : 𝕜) • b.indicatorSum (fun _ ↦ 1) (A \ B)‖ by
            rw [hX.norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]]; congr 1
        rw [indicatorSum_def, Finset.smul_sum]; exact Finset.sum_congr rfl fun n hn ↦ by
          rw [one_smul, smul_smul, mul_assoc,
            inv_mul_cancel₀ (norm_pos_iff.mp (hα_pos.trans_le (hAB_ge n hn))), mul_one]]
      simpa only [mul_assoc] using norm_sum_smul_le_four_rpow hX hp
        (mul_nonneg hKu0.le (hX.norm_nonneg _)) (A \ B) (fun n ↦ b.coord n (x - z) • b n)
        (fun n ↦ ((α : ℝ) : 𝕜) * (b.coord n (x - z))⁻¹) (fun n hn ↦ by
          rw [norm_mul, RCLike.norm_ofReal, abs_of_pos hα_pos, norm_inv,
            mul_inv_le_iff₀ (hα_pos.trans_le (hAB_ge n hn)), one_mul]; exact hAB_ge n hn)
        fun F _ ↦ by simpa only [proj_def] using hKu_le F (x - z)
    exact ((norm_proj_le_of_coord_le hX hp hα_nn (B \ A) x
      (fun n hn ↦ Finset.le_sup' (fun k ↦ ‖b.coord k x‖) hn)
      (fun ε hε ↦ hCsd_le (B \ A) (A \ B) ε (fun _ ↦ 1) (card_sdiff_eq (hAc.trans hBc.symm)).le
        hε (isUnitSign_const_one.isUnitSignOn _))).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left hAB1 (mul_nonneg (NormedSpace.pConvexityConst_pos hp.pos).le
        hCsd0.le)).trans_eq (by dsimp only [M_c]; ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hBA, b.proj_empty, hX.norm_zero]
    exact mul_nonneg hMc0.le (hX.norm_nonneg _)

/-- **Konyagin–Temlyakov Greedy Characterization**:
in any quasi-Banach space, `b.IsGreedy ↔ b.IsUnconditional ∧ b.IsSuperDemocratic`. -/
theorem isGreedy_iff_isUnconditional_and_isSuperDemocratic {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) :
    b.IsGreedy ↔ b.IsUnconditional ∧ b.IsSuperDemocratic := by
  classical constructor
  · intro hg; obtain ⟨C, hCg⟩ := b.isGreedy_iff.mp hg
    obtain ⟨hC0, hCle⟩ := (b.isGreedyWith_iff C).mp hCg
    have hcomp : ∀ (A : Finset ℕ) (x : X), ‖x - b.proj A x‖ ≤ C * ‖x‖ := fun A x ↦ by
      obtain ⟨_, c₂, hc₁, hbn, hcn⟩ := b.seminormalized
      have hc₂ : 0 ≤ c₂ := (hc₁.trans_le ((hbn 0).1.trans (hbn 0).2)).le
      set t : ℝ := 2 * c₂ * ‖x‖ + 1; have ht_pos : 0 < t := by nlinarith [hX.norm_nonneg x]
      let y : X := x + ((t : ℝ) : 𝕜) • b.unsignedIndicatorSum A
      have hA_g : b.IsGreedySet y A := (b.isGreedySet_iff y A).mpr fun n hn k hk ↦ by
        simp only [y, map_add, map_smul, coord_uind, ite_eq_left hn, ite_eq_right hk,
          smul_eq_mul, mul_one, mul_zero, add_zero]
        have h1 : ‖(t : 𝕜)‖ ≤ ‖b.coord n x + (t : 𝕜)‖ + ‖b.coord n x‖ :=
          (show ‖(t : 𝕜)‖ = ‖(b.coord n x + (t : 𝕜)) - b.coord n x‖ by ring_nf).trans_le
            (norm_sub_le _ _)
        rw [RCLike.norm_ofReal, abs_of_pos ht_pos] at h1; linarith [hcn n x, hcn k x]
      exact ((show y - b.proj A y = x - b.proj A x from eq_of_coord_eq b fun i ↦ by
        simp only [y, map_sub, map_add, map_smul, coord_proj, coord_uind]
        by_cases hi : i ∈ A <;> simp [hi]) ▸ le_gammaError hX rfl hA_g).trans
        ((hCle A.card y).trans (mul_le_mul_of_nonneg_left ((sigmaError_le hX A (fun _ ↦ (t : 𝕜))
          rfl).trans_eq <| by
            rw [show ∑ n ∈ A, (t : 𝕜) • b n = ((t : ℝ) : 𝕜) • b.unsignedIndicatorSum A by
              rw [unsignedIndicatorSum_def, Finset.smul_sum], add_sub_cancel_right]) hC0.le))
    refine ⟨b.isUnconditional_iff.mpr ⟨K * (1 + C), (b.isUnconditionalWith_iff _).mpr
      ⟨mul_pos (zero_lt_one.trans_le hX.one_le) (by linarith), fun A x ↦
        (show x - (x - b.proj A x) = b.proj A x by abel) ▸ norm_sub_le_mul_of_le hX (hcomp A x)⟩⟩,
      b.isSuperDemocratic_iff.mpr ⟨C * C, (b.isSuperDemocraticWith_iff _).mpr
        ⟨mul_pos hC0 hC0, fun A B ε δ hAB hε hδ ↦ ?_⟩⟩⟩
    obtain ⟨_, D, hDc, _, _, _, hDA, hDB⟩ := exists_disjoint_above A B
    let y : X := b.indicatorSum ε A + b.unsignedIndicatorSum D
    have hstep1 : ‖b.indicatorSum ε A‖ ≤ C * ‖b.unsignedIndicatorSum D‖ :=
      ((show y - b.proj D y = b.indicatorSum ε A from eq_of_coord_eq b fun i ↦ by
        simp only [y, map_sub, map_add, coord_proj, coord_ind, coord_uind]
        by_cases hiD : i ∈ D; · simp [hiD, Finset.disjoint_left.mp hDA hiD]
        · simp [hiD]) ▸ le_gammaError hX hDc (isGreedySet_ind_add_u hDA hε)).trans
        ((hCle A.card y).trans (mul_le_mul_of_nonneg_left ((sigmaError_le hX A ε rfl).trans_eq <|
          by dsimp only [y]; rw [← indicatorSum_def, add_sub_cancel_left]) hC0.le))
    let z : X := b.unsignedIndicatorSum D + b.indicatorSum δ B
    have hσz : b.sigmaError B.card z ≤ ‖b.indicatorSum δ B‖ :=
      (b.sigmaError_antitone hX z hAB).trans <| (sigmaError_le hX D (fun _ ↦ 1) hDc).trans_eq <| by
        rw [show ∑ n ∈ D, (1 : 𝕜) • b n = b.unsignedIndicatorSum D by
          simp [unsignedIndicatorSum_def]]; dsimp only [z]; rw [add_sub_cancel_left]
    exact hstep1.trans ((mul_le_mul_of_nonneg_left (((show z - b.proj B z =
      b.unsignedIndicatorSum D from eq_of_coord_eq b fun i ↦ by
        simp only [z, map_sub, map_add, coord_proj, coord_ind, coord_uind]
        by_cases hiB : i ∈ B; · simp [hiB, Finset.disjoint_right.mp hDB hiB]
        · simp [hiB]) ▸ le_gammaError hX rfl (isGreedySet_u_add_ind hDB hδ)).trans
      ((hCle B.card z).trans (mul_le_mul_of_nonneg_left hσz hC0.le))) hC0.le).trans_eq (by ring))
  · rintro ⟨hu, hsd⟩; obtain ⟨hc₁, hlo, hhi⟩ := aoki_bounds hX
    let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
    let b' := WithRenorm.transferBasis _ hX b hc₁ one_pos hlo hhi
    rw [← WithRenorm.isGreedy_iff hX b hc₁ one_pos hlo hhi hX']
    exact let ⟨_, hKu⟩ := b'.isUnconditional_iff.mp ((WithRenorm.isUnconditional_iff ..).mpr hu)
      let ⟨_, hCsd⟩ := b'.isSuperDemocratic_iff.mp ((WithRenorm.isSuperDemocratic_iff ..).mpr hsd)
      isGreedy_pBanach hX' (WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX) hKu hCsd
end SignAndGreedy

/-! ### Section 3: Partially greedy Schauder characterization -/
section PartiallyGreedy
private theorem isPartiallyGreedy_pBanach {b : MarkushevichBasis 𝕜 X} {K p C_q C_sc : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hq : b.IsQuasiGreedyWith C_q) (hsc : b.IsSuperConservativeWith C_sc) :
    b.IsPartiallyGreedy := by
  classical
  have hCq0 : 0 < C_q := ((b.isQuasiGreedyWith_iff C_q).mp hq).1
  obtain ⟨hCsc0, hCsc_le⟩ := (b.isSuperConservativeWith_iff C_sc).mp hsc
  have hsq := hq.isStrongQuasiGreedyWith_of_isPSubadditiveNorm hX hp
  set C_sq : ℝ := (1 + C_q ^ p) ^ (1 / p); set Γ_b : ℝ := C_sq ^ 2 * etaP p C_sq
  have hCsq0 : 0 < C_sq := ((b.isStrongQuasiGreedyWith_iff C_sq).mp hsq).1
  set M_c : ℝ := NormedSpace.pConvexityConst p * C_sc * Γ_b
  have hMc0 : 0 < M_c := mul_pos (mul_pos (NormedSpace.pConvexityConst_pos hp.pos) hCsc0)
    (mul_pos (sq_pos_of_pos hCsq0) (etaP_pos hp.pos hCsq0))
  refine b.isPartiallyGreedy_iff.mpr ⟨(C_q ^ p + M_c ^ p) ^ (1 / p),
    (b.isPartiallyGreedyWith_iff _).mpr ⟨by positivity, fun m x ↦
      gammaError_le_of hX fun A hAc hAg ↦ ?_⟩⟩
  rw [betaError_def]; have hAg' := (b.isGreedySet_iff x A).mp hAg
  let R : Finset ℕ := Finset.range m; let y : X := x - b.partialSum m x
  have hcard_eq : (R \ A).card = (A \ R).card :=
    card_sdiff_eq (hAc.trans (Finset.card_range m).symm)
  have hcoord_y : ∀ n : ℕ, b.coord n y = if n ∈ R then 0 else b.coord n x := fun n ↦ by
    simp only [y, R, map_sub, coord_pSum, Finset.mem_range]; split_ifs <;> simp
  have hAR_g : b.IsGreedySet y (A \ R) := (b.isGreedySet_iff y (A \ R)).mpr fun n hn k hk ↦ by
    rw [hcoord_y n, ite_eq_right (Finset.mem_sdiff.mp hn).2, hcoord_y k]
    split_ifs with hkR; · rw [norm_zero]; exact norm_nonneg _
    · exact hAg' n (Finset.mem_sdiff.mp hn).1 k fun h ↦ hk (Finset.mem_sdiff.mpr ⟨h, hkR⟩)
  rw [show x - b.proj A x = (y - b.proj (A \ R) y) + b.proj (R \ A) x from eq_of_coord_eq b
    fun i ↦ by simp only [map_sub, map_add, coord_proj, hcoord_y i]
               by_cases hiA : i ∈ A <;> by_cases hiR : i ∈ R <;> simp [hiA, hiR, Finset.mem_sdiff]]
  refine add_rpow_norm_le hX hp hCq0.le hMc0.le (hX.norm_nonneg _)
    (hq.norm_sub_proj_le hX y hAR_g) ?_
  by_cases hRA : (R \ A).Nonempty
  · have hAR_ne : (A \ R).Nonempty := Finset.card_pos.mp (hcard_eq ▸ Finset.card_pos.mpr hRA)
    have hU := (inf_mul_indicatorSum_eq hX y hAR_ne).symm ▸
      hsq.norm_restrictedTruncation_le hX hp y hAR_g
    exact ((norm_proj_le_of_coord_le hX hp (μ := (A \ R).inf' hAR_ne (fun n ↦ ‖b.coord n y‖))
      ((Finset.le_inf'_iff hAR_ne _).mpr fun _ _ ↦ norm_nonneg _) (R \ A) x
      (fun n hn ↦ (Finset.le_inf'_iff hAR_ne _).mpr fun k hk ↦ by
        rw [hcoord_y k, ite_eq_right (Finset.mem_sdiff.mp hk).2]
        exact hAg' k (Finset.mem_sdiff.mp hk).1 n (Finset.mem_sdiff.mp hn).2)
      (fun ε hε ↦ hCsc_le (R \ A) (A \ R) ε _ hcard_eq.le ((finsetLt_iff _ _).mpr fun a ha c hc ↦
        by have := Finset.mem_range.mp (Finset.mem_sdiff.mp ha).1
           have : ¬ c < m := fun h ↦ (Finset.mem_sdiff.mp hc).2 (Finset.mem_range.mpr h); omega)
        hε ((isUnitSignOn_iff _ _).mpr fun _ _ ↦ norm_unitSign _))).trans_eq (by ring)).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU hCsc0.le)
        (NormedSpace.pConvexityConst_pos hp.pos).le).trans_eq (by dsimp only [M_c]; ring))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hRA, b.proj_empty, hX.norm_zero]
    exact mul_nonneg hMc0.le (hX.norm_nonneg _)

/-- **Partially Greedy Schauder Characterization**:
a Schauder basis of any quasi-Banach space is partially greedy if and only if it is quasi-greedy
and super-conservative. -/
theorem IsSchauder.isPartiallyGreedy_iff {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hS : b.IsSchauder) :
    b.IsPartiallyGreedy ↔ b.IsQuasiGreedy ∧ b.IsSuperConservative := by
  classical constructor
  · intro hpg; obtain ⟨C, hC⟩ := b.isPartiallyGreedy_iff.mp hpg
    obtain ⟨hC0, hCle⟩ := (b.isPartiallyGreedyWith_iff C).mp hC
    obtain ⟨K_b, hKb⟩ := b.isSchauder_iff.mp hS
    obtain ⟨hKb0, hKb_le⟩ := (b.isSchauderWith_iff K_b).mp hKb
    refine ⟨b.isQuasiGreedy_iff.mpr ⟨C * (K * (1 + K_b)), (b.isQuasiGreedyWith_iff _).mpr
      ⟨mul_pos hC0 (mul_pos (zero_lt_one.trans_le hX.one_le) (by linarith)), fun m x ↦
        (hCle m x).trans ((mul_le_mul_of_nonneg_left (b.betaError_def m x ▸
          norm_sub_le_mul_of_le hX (hKb_le m x)) hC0.le).trans_eq (by ring))⟩⟩,
      b.isSuperConservative_iff.mpr ⟨2 * C * K_b, (b.isSuperConservativeWith_iff _).mpr
        ⟨by positivity, fun A B ε δ hAB hlt hε hδ ↦ ?_⟩⟩⟩
    by_cases hAne : A.Nonempty
    · let m : ℕ := A.max' hAne + 1; let D : Finset ℕ := Finset.range m \ A
      have hA_sub : A ⊆ Finset.range m := fun a ha ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' A a ha))
      have hB_ge : ∀ c ∈ B, m ≤ c := fun c hc ↦
        (finsetLt_iff _ _).mp hlt (A.max' hAne) (Finset.max'_mem A hAne) c hc
      obtain ⟨B₀, N, hB₀B, hB₀c, hB₀N⟩ := exists_initial_subset_of_card_le hAB
      have hDB₀ : Disjoint D B₀ := Finset.disjoint_left.mpr fun d hd hdB₀ ↦
        Nat.not_le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hd).1) (hB_ge d (hB₀B hdB₀))
      have hAB₀ : Disjoint A B₀ := Finset.disjoint_left.mpr fun a ha haB₀ ↦
        Nat.not_le_of_lt (Finset.mem_range.mp (hA_sub ha)) (hB_ge a (hB₀B haB₀))
      let x : X := b.indicatorSum ε A + (2 : 𝕜) • b.unsignedIndicatorSum D +
        (2 : 𝕜) • b.indicatorSum δ B₀
      let G : Finset ℕ := D ∪ B₀
      have hGc : G.card = m := by
        rw [Finset.card_union_of_disjoint hDB₀, hB₀c, Finset.card_sdiff,
          Finset.inter_eq_left.mpr hA_sub, Finset.card_range]
        have := (Finset.card_le_card hA_sub).trans_eq (Finset.card_range m); omega
      have hcx : ∀ n, b.coord n x = (if n ∈ A then ε n else 0) + (if n ∈ D then (2 : 𝕜) else 0) +
          (if n ∈ B₀ then (2 : 𝕜) * δ n else 0) := fun n ↦ by
        simp only [x, map_add, map_smul, coord_ind, coord_uind, smul_eq_mul, mul_ite, mul_one,
          mul_zero]
      have hGg : b.IsGreedySet x G := (b.isGreedySet_iff x G).mpr fun n hn k hk ↦ by
        have hnn : ‖b.coord n x‖ = 2 := by
          rw [hcx n]; rcases Finset.mem_union.mp hn with hnD | hnB₀
          · simp [Finset.disjoint_left.mp Finset.sdiff_disjoint hnD, hnD,
              Finset.disjoint_left.mp hDB₀ hnD]
          · rw [ite_eq_right (Finset.disjoint_right.mp hAB₀ hnB₀),
              ite_eq_right (Finset.disjoint_right.mp hDB₀ hnB₀), ite_eq_left hnB₀, zero_add,
              zero_add, norm_mul, RCLike.norm_ofNat, (isUnitSignOn_iff _ _).mp hδ n (hB₀B hnB₀),
              mul_one]
        rw [hnn, hcx k, ite_eq_right (fun h ↦ hk (Finset.mem_union_left B₀ h)),
          ite_eq_right (fun h ↦ hk (Finset.mem_union_right D h)), add_zero, add_zero]
        split_ifs with hkA; · rw [(isUnitSignOn_iff _ _).mp hε k hkA]; norm_num
        · simp
      have hxG : x - b.proj G x = b.indicatorSum ε A := eq_of_coord_eq b fun i ↦ by
        rw [map_sub, coord_proj, hcx i, coord_ind]
        by_cases hiD : i ∈ D <;> by_cases hiB₀ : i ∈ B₀
        · exact False.elim (Finset.disjoint_left.mp hDB₀ hiD hiB₀)
        · simp [G, hiD, hiB₀, Finset.disjoint_left.mp Finset.sdiff_disjoint hiD]
        · simp [G, hiD, hiB₀, Finset.disjoint_right.mp hAB₀ hiB₀]
        · simp [G, hiD, hiB₀]
      have hxSm : x - b.partialSum m x = (2 : 𝕜) • b.indicatorSum δ B₀ := eq_of_coord_eq b fun i ↦
        by
          rw [map_sub, coord_pSum, hcx i, map_smul, coord_ind, smul_eq_mul, mul_ite, mul_zero]
          by_cases him : i < m
          · simp [him, show i ∉ B₀ from fun h ↦ Nat.not_le_of_lt him (hB_ge i (hB₀B h))]
          · simp [him, show i ∉ A from fun h ↦ him (Finset.mem_range.mp (hA_sub h)),
              show i ∉ D from fun h ↦ him (Finset.mem_range.mp (Finset.mem_sdiff.mp h).1)]
      have hB₀n : ‖b.indicatorSum δ B₀‖ ≤ K_b * ‖b.indicatorSum δ B‖ :=
        (congrArg (‖·‖) (eq_of_coord_eq b fun i ↦ by
          simp only [coord_pSum, coord_ind, ← hB₀N, Finset.mem_inter, Finset.mem_range]
          by_cases hiN : i < N <;> by_cases hiB : i ∈ B <;> simp [hiN, hiB])).trans_le (hKb_le N _)
      exact ((hxG ▸ le_gammaError hX hGc hGg).trans (hCle m x)).trans <| by
        rw [betaError_def, hxSm, hX.norm_smul, RCLike.norm_ofNat]
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hB₀n zero_le_two) hC0.le).trans_eq (by ring)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hAne, b.indicatorSum_empty, hX.norm_zero]
      exact mul_nonneg (by positivity) (hX.norm_nonneg _)
  · rintro ⟨hq, hsc⟩; obtain ⟨hc₁, hlo, hhi⟩ := aoki_bounds hX
    let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
    let b' := WithRenorm.transferBasis _ hX b hc₁ one_pos hlo hhi
    rw [← WithRenorm.isPartiallyGreedy_iff hX b hc₁ one_pos hlo hhi hX']
    obtain ⟨_, hCq⟩ := b'.isQuasiGreedy_iff.mp
      ((WithRenorm.isQuasiGreedy_iff hX b hc₁ one_pos hlo hhi hX').mpr hq)
    obtain ⟨_, hCsc⟩ := b'.isSuperConservative_iff.mp
      ((WithRenorm.isSuperConservative_iff ..).mpr hsc)
    exact isPartiallyGreedy_pBanach hX' (WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX)
      hCq hCsc
end PartiallyGreedy

/-! ### Section 4: Semi-greedy Schauder characterization -/
section SemiGreedy
/-- Quantitative forward semi-greedy bound in a `p`-subadditive quasi-normed space under strong
`C_q`-quasi-greediness and `C_sd`-super-democracy. -/
theorem IsStrongQuasiGreedyWith.isSemiGreedyWith_of_isSuperDemocraticWith
    {b : MarkushevichBasis 𝕜 X} {K p C_q C_sd : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hq : b.IsStrongQuasiGreedyWith C_q) (hsd : b.IsSuperDemocraticWith C_sd) :
    b.IsSemiGreedyWith
      ((2 * (C_q ^ 2 * etaP p C_q) ^ p +
        (2 * NormedSpace.pConvexityConst p * C_sd * C_q ^ 2 * etaP p C_q) ^ p) ^ (1 / p)) := by
  classical
  have hCq0 : 0 < C_q := ((b.isStrongQuasiGreedyWith_iff C_q).mp hq).1
  obtain ⟨hCsd0, hCsd_le⟩ := (b.isSuperDemocraticWith_iff C_sd).mp hsd
  set Γ_b : ℝ := C_q ^ 2 * etaP p C_q; set M_2 : ℝ := 2 * NormedSpace.pConvexityConst p * C_sd * Γ_b
  set C_sg : ℝ := (2 * Γ_b ^ p + M_2 ^ p) ^ (1 / p)
  have hΓ0 : 0 < Γ_b := mul_pos (sq_pos_of_pos hCq0) (etaP_pos hp.pos hCq0)
  have hM20 : 0 < M_2 :=
    mul_pos (mul_pos (mul_pos two_pos (NormedSpace.pConvexityConst_pos hp.pos)) hCsd0) hΓ0
  have hCsg0 : 0 < C_sg := by positivity
  rw [show (2 * (C_q ^ 2 * etaP p C_q) ^ p +
      (2 * NormedSpace.pConvexityConst p * C_sd * C_q ^ 2 * etaP p C_q) ^ p) ^ (1 / p) = C_sg by
    dsimp only [C_sg, M_2, Γ_b]; ring_nf, b.isSemiGreedyWith_iff]
  refine ⟨hCsg0, fun m x ↦ thetaError_le_of hX fun A hAc hAg ↦
    le_mul_sigmaError hCsg0 fun B c hBc ↦ ?_⟩
  have hAg' := (b.isGreedySet_iff x A).mp hAg; let z : X := ∑ n ∈ B, c n • b n
  obtain ⟨k_max, hk_notA, hk_max⟩ : ∃ k ∉ A, ∀ j ∉ A, ‖b.coord j x‖ ≤ ‖b.coord k x‖ := by
    by_cases hall : ∀ j ∉ A, ‖b.coord j x‖ = 0
    · exact let ⟨k, hk⟩ := Infinite.exists_notMem_finset A
        ⟨k, hk, fun j hj ↦ by rw [hall j hj, hall k hk]⟩
    · push Not at hall; obtain ⟨j₀, hj₀A, hj₀ne⟩ := hall
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (by simpa using (b.tendsto_coord_zero hX x).norm))
        ‖b.coord j₀ x‖ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hj₀ne))
      have hj₀S : j₀ ∈ Finset.range (max N (j₀ + 1)) \ A :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hj₀A⟩
      obtain ⟨k, hkS, hkmax⟩ := Finset.exists_max_image _ (fun n ↦ ‖b.coord n x‖) ⟨j₀, hj₀S⟩
      refine ⟨k, (Finset.mem_sdiff.mp hkS).2, fun j hjA ↦ ?_⟩
      by_cases hjM : j < max N (j₀ + 1)
      · exact hkmax j (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hjM, hjA⟩)
      · have hlt := (hN j (by omega)).le
        rw [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at hlt
        exact hlt.trans (hkmax j₀ hj₀S)
  set α : ℝ := ‖b.coord k_max x‖; have hα_nn : 0 ≤ α := norm_nonneg _
  have hα_in : ∀ n ∈ A, α ≤ ‖b.coord n x‖ := fun n hn ↦ hAg' n hn k_max hk_notA
  let Δ : Finset ℕ := (A ∪ B).filter (fun n ↦ α < ‖b.coord n (x - z)‖)
  have hcoord_out_B : ∀ n ∉ B, b.coord n (x - z) = b.coord n x := fun n hn ↦ by
    rw [map_sub, b.coord_sum, ite_eq_right hn, sub_zero]
  have hΔ_mem : ∀ n, n ∈ Δ ↔ α < ‖b.coord n (x - z)‖ := fun n ↦ by
    simp only [Δ, Finset.mem_filter, Finset.mem_union]
    refine ⟨(·.2), fun hgt ↦ ⟨by_contra fun hnot ↦ ?_, hgt⟩⟩
    push Not at hnot; linarith [hcoord_out_B n hnot.2 ▸ hk_max n hnot.1]
  let T : X := b.levelTruncation α (x - z) Δ; let h : X := b.proj A x - b.proj A T
  have hh_dist : b.distToSpan A x ≤ ‖x - h‖ := b.distToSpan_def A x ▸
    csInf_le ⟨0, fun _ ⟨_, hr⟩ ↦ hr ▸ hX.norm_nonneg _⟩ ⟨fun n ↦ b.coord n x - b.coord n T, by
      congr 2; dsimp only [h]; simp only [proj_def, ← Finset.sum_sub_distrib, sub_smul]⟩
  have hdecomp : x - h = T + b.proj (B \ A) (x - T) := eq_of_coord_eq b fun i ↦ by
    simp only [h, map_sub, map_add, coord_proj]
    by_cases hiA : i ∈ A
    · simp [hiA, show i ∉ B \ A from fun hi ↦ (Finset.mem_sdiff.mp hi).2 hiA]
    · by_cases hiB : i ∈ B; · simp [hiA, Finset.mem_sdiff.mpr ⟨hiB, hiA⟩]
      · have hiΔ : i ∉ Δ := by rw [hΔ_mem, hcoord_out_B i hiB]; exact not_lt.mpr (hk_max i hiA)
        simp [hiA, show i ∉ B \ A from fun hi ↦ hiB (Finset.mem_sdiff.mp hi).1, T,
          b.coord_levelTruncation, ite_eq_right hiΔ, hcoord_out_B i hiB]
  have hT_le : ‖T‖ ≤ (2 : ℝ) ^ (1 / p) * Γ_b * ‖x - z‖ := by
    simpa only [Γ_b, mul_assoc] using hq.norm_levelTruncation_le_two_rpow hX hp hα_nn (x - z)
      ((b.isGreedySet_iff _ _).mpr fun n hn j hj ↦
        (not_lt.mp (mt (hΔ_mem j).mpr hj)).trans ((hΔ_mem n).mp hn).le)
      fun n hn ↦ ((hΔ_mem n).mp hn).le
  have hPBA_le : ‖b.proj (B \ A) (x - T)‖ ≤ M_2 * ‖x - z‖ := by
    by_cases hBA : (B \ A).Nonempty
    · have hcard_eq : (B \ A).card = (A \ B).card := card_sdiff_eq (hAc.trans hBc.symm)
      obtain ⟨Λ, hΛc, hΛg⟩ := b.exists_isGreedySet_card hX (B \ A).card (x - z)
      have hΛ_ne : Λ.Nonempty := Finset.card_pos.mp (hΛc.symm ▸ Finset.card_pos.mpr hBA)
      have hα_le_inf : α ≤ Λ.inf' hΛ_ne (fun n ↦ ‖b.coord n (x - z)‖) :=
        (Finset.le_inf'_iff hΛ_ne _).mpr fun n hn ↦ by
          by_cases hsub : A \ B ⊆ Λ
          · have hn' : n ∈ A \ B := (Finset.eq_of_subset_of_card_le hsub (by omega)).symm ▸ hn
            rw [hcoord_out_B n (Finset.mem_sdiff.mp hn').2]
            exact hα_in n (Finset.mem_sdiff.mp hn').1
          · obtain ⟨j, hjAB, hjΛ⟩ := Finset.not_subset.mp hsub
            exact (hα_in j (Finset.mem_sdiff.mp hjAB).1).trans <|
              (hcoord_out_B j (Finset.mem_sdiff.mp hjAB).2 ▸
                (b.isGreedySet_iff _ _).mp hΛg n hn j hjΛ)
      have hU := (inf_mul_indicatorSum_eq hX (x - z) hΛ_ne).symm ▸
        hq.norm_restrictedTruncation_le hX hp (x - z) hΛg
      exact ((norm_proj_le_of_coord_le hX hp (mul_nonneg zero_le_two hα_nn) (B \ A) (x - T)
        (fun i hi ↦ by
          have hTα : ‖b.coord i T‖ ≤ α := by
            dsimp only [T]; rw [b.coord_levelTruncation]; split_ifs with hiΔ
            · rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg hα_nn, norm_unitSign, mul_one]
            · exact not_lt.mp (mt (hΔ_mem i).mpr hiΔ)
          rw [map_sub]
          linarith [norm_sub_le (b.coord i x) (b.coord i T), hk_max i (Finset.mem_sdiff.mp hi).2])
        (fun η hη ↦ hCsd_le (B \ A) Λ η _ hΛc.ge hη
          ((isUnitSignOn_iff _ _).mpr fun _ _ ↦ norm_unitSign _))).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hα_le_inf (hX.norm_nonneg _)).trans
          hU) (mul_nonneg (mul_nonneg zero_le_two (NormedSpace.pConvexityConst_pos hp.pos).le)
          hCsd0.le)).trans_eq (by dsimp only [M_2]; ring))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hBA, b.proj_empty, hX.norm_zero]
      exact mul_nonneg hM20.le (hX.norm_nonneg _)
  have hroot := add_rpow_norm_le hX hp (mul_nonneg (by positivity) hΓ0.le) hM20.le
    (hX.norm_nonneg _) hT_le hPBA_le
  rw [← hdecomp, Real.mul_rpow (by positivity) hΓ0.le, ← Real.rpow_mul zero_le_two,
    one_div_mul_cancel hp.pos.ne', Real.rpow_one] at hroot
  exact hh_dist.trans hroot

/-- Quantitative forward semi-greedy bound in a `p`-subadditive quasi-normed space under
`C_q`-quasi-greediness and `C_sd`-super-democracy. -/
theorem IsQuasiGreedyWith.isSemiGreedyWith_of_isSuperDemocraticWith
    {b : MarkushevichBasis 𝕜 X} {K p C_q C_sd : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hq : b.IsQuasiGreedyWith C_q) (hsd : b.IsSuperDemocraticWith C_sd) :
    b.IsSemiGreedyWith
      ((2 * (((1 + C_q ^ p) ^ (1 / p)) ^ 2 * etaP p ((1 + C_q ^ p) ^ (1 / p))) ^ p +
        (2 * NormedSpace.pConvexityConst p * C_sd * ((1 + C_q ^ p) ^ (1 / p)) ^ 2 *
          etaP p ((1 + C_q ^ p) ^ (1 / p))) ^ p) ^ (1 / p)) :=
  (hq.isStrongQuasiGreedyWith_of_isPSubadditiveNorm hX hp
    |>.isSemiGreedyWith_of_isSuperDemocraticWith hX hp hsd)

/-- Quantitative super-democracy bound for a semi-greedy Schauder basis in a `p`-subadditive
quasi-normed space: `C_sd ≤ K_b * (1 + K_b ^ p) ^ (1 / p) * C_sg ^ 2`. -/
theorem IsSchauderWith.isSuperDemocraticWith_of_isSemiGreedyWith
    {b : MarkushevichBasis 𝕜 X} {K p K_b C_sg : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hKb : b.IsSchauderWith K_b) (hsg : b.IsSemiGreedyWith C_sg) :
    b.IsSuperDemocraticWith (K_b * (1 + K_b ^ p) ^ (1 / p) * C_sg ^ 2) := by
  classical
  obtain ⟨hKb0, hKb_le⟩ := (b.isSchauderWith_iff K_b).mp hKb
  have hsg0 : 0 < C_sg := ((b.isSemiGreedyWith_iff C_sg).mp hsg).1
  set K_tail : ℝ := (1 + K_b ^ p) ^ (1 / p); have hKt0 : 0 < K_tail := by positivity
  refine (b.isSuperDemocraticWith_iff _).mpr ⟨by positivity, fun A B ε δ hAB hε hδ ↦ ?_⟩
  obtain ⟨N, C, hCc, hA_lt, hB_lt, hC_ge, hCA, hCB⟩ := exists_disjoint_above A B
  have hstep1 : ‖b.indicatorSum ε A‖ ≤ K_b * C_sg * ‖b.unsignedIndicatorSum C‖ :=
    semiGreedy_step hX hKb0 hsg hCc (isGreedySet_ind_add_u hCA hε)
      ((sigmaError_le hX A ε rfl).trans_eq <| by rw [← indicatorSum_def, add_sub_cancel_left])
      fun c ↦ (congrArg (‖·‖) (by simpa only [one_smul] using
        (partialSum_sub_span_eq (b := b) (N := N) (S := C) (u := b.indicatorSum ε A)
          (fun i hi ↦ by rw [coord_ind, ite_eq_right (fun h ↦ Nat.not_le_of_lt (hA_lt i h) hi)])
          hC_ge c 1).symm)).trans_le (hKb_le N _)
  have hstep2 : ‖b.unsignedIndicatorSum C‖ ≤ K_tail * C_sg * ‖b.indicatorSum δ B‖ :=
    semiGreedy_step hX hKt0 hsg rfl (isGreedySet_u_add_ind hCB hδ)
      ((b.sigmaError_antitone hX _ hAB).trans <| (sigmaError_le hX C (fun _ ↦ 1) hCc).trans_eq <|
        by rw [show ∑ n ∈ C, (1 : 𝕜) • b n = b.unsignedIndicatorSum C by
            simp [unsignedIndicatorSum_def], add_sub_cancel_left]) fun c ↦
        (congrArg (‖·‖) (by simpa only [one_smul, add_comm] using
          (tail_sub_span_eq (b := b) (N := N) (A := B) (S := C) (u := b.indicatorSum δ B)
            (fun i hi ↦ by rw [coord_ind, ite_eq_right (fun h ↦ Nat.not_le_of_lt (hB_lt i h) hi)])
            hB_lt hC_ge c 1).symm)).trans_le
          (hKb.norm_sub_partialSum_le_of_isPSubadditiveNorm hX hp N _)
  exact (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 (mul_pos hKb0 hsg0).le)).trans_eq (by ring)

/-- Quantitative quasi-greediness bound for a semi-greedy Schauder basis in a `p`-subadditive
quasi-normed space: `C_q ≤ K_b * C_sg * (1 + (1 + K_b ^ p) * C_sg ^ p) ^ (1 / p)`. -/
theorem IsSchauderWith.isQuasiGreedyWith_of_isSemiGreedyWith
    {b : MarkushevichBasis 𝕜 X} {K p K_b C_sg : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X p)
    (hKb : b.IsSchauderWith K_b) (hsg : b.IsSemiGreedyWith C_sg) :
    b.IsQuasiGreedyWith (K_b * C_sg * (1 + (1 + K_b ^ p) * C_sg ^ p) ^ (1 / p)) := by
  classical
  obtain ⟨hKb0, hKb_le⟩ := (b.isSchauderWith_iff K_b).mp hKb
  have hsg0 : 0 < C_sg := ((b.isSemiGreedyWith_iff C_sg).mp hsg).1
  set K_tail : ℝ := (1 + K_b ^ p) ^ (1 / p); have hKt0 : 0 < K_tail := by positivity
  set C_q : ℝ := K_b * C_sg * (1 + (1 + K_b ^ p) * C_sg ^ p) ^ (1 / p)
  have hCq0 : 0 < C_q := by positivity
  have hfin : ∀ (N : ℕ) (x : X) (A : Finset ℕ), b.partialSum N x = x → A ⊆ Finset.range N →
      b.IsGreedySet x A → ‖x - b.proj A x‖ ≤ C_q * ‖x‖ := fun N x A hxN hAN hAg ↦ by
    have hAg' := (b.isGreedySet_iff x A).mp hAg
    have hcoord_ge : ∀ n, N ≤ n → b.coord n x = 0 := fun n hn ↦ by
      rw [← hxN, coord_pSum, ite_eq_right (by omega)]
    let α : ℝ := ((Finset.range N \ A).sup (fun n ↦ ‖b.coord n x‖₊) : NNReal)
    have hα_nn : 0 ≤ α := NNReal.coe_nonneg _
    have hα_out : ∀ k ∉ A, ‖b.coord k x‖ ≤ α := fun k hk ↦ by
      by_cases hkN : k < N
      · exact NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun n ↦ ‖b.coord n x‖₊)
          (Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hkN, hk⟩))
      · rw [hcoord_ge k (by omega), norm_zero]; exact hα_nn
    have hα_in : ∀ n ∈ A, α ≤ ‖b.coord n x‖ := fun n hn ↦ by
      rw [← coe_nnNorm]; exact NNReal.coe_le_coe.mpr
        (Finset.sup_le fun k hk ↦ hAg' n hn k (Finset.mem_sdiff.mp hk).2)
    let C : Finset ℕ := Finset.Ico N (N + A.card); have hCc : C.card = A.card := by simp [C]
    have hC_ge : ∀ c ∈ C, N ≤ c := fun c hc ↦ (Finset.mem_Ico.mp hc).1
    have hCA : Disjoint C A := Finset.disjoint_left.mpr fun c hc hcA ↦
      Nat.not_le_of_lt (Finset.mem_range.mp (hAN hcA)) (hC_ge c hc)
    let z : X := (x - b.proj A x) + ((α : ℝ) : 𝕜) • b.unsignedIndicatorSum C
    let y : X := x + ((α : ℝ) : 𝕜) • b.unsignedIndicatorSum C
    have hsubA : ‖x - b.proj A x‖ ≤ K_b * C_sg * ‖y‖ :=
      semiGreedy_step hX hKb0 hsg hCc
        ((b.isGreedySet_iff z C).mpr fun n hn k hk ↦ by
          simp only [z, map_add, map_sub, map_smul, coord_proj, coord_uind, ite_eq_left hn,
            ite_eq_right hk, ite_eq_right (Finset.disjoint_left.mp hCA hn), sub_zero,
            hcoord_ge n (hC_ge n hn), zero_add, add_zero, smul_eq_mul, mul_one, mul_zero,
            RCLike.norm_ofReal, abs_of_nonneg hα_nn]
          split_ifs with hkA; · rw [sub_self, norm_zero]; exact hα_nn
          · rw [sub_zero]; exact hα_out k hkA)
        ((sigmaError_le hX A (fun n ↦ -b.coord n x) rfl).trans_eq <| by
          rw [show ∑ n ∈ A, (-b.coord n x) • b n = -b.proj A x by
            simp [proj_def, Finset.sum_neg_distrib]]; dsimp only [z, y]; congr 1; abel) fun d ↦ by
        rw [← partialSum_sub_span_eq (b := b) (N := N) (S := C) (u := x - b.proj A x)
          (fun i hi ↦ by rw [map_sub, hcoord_ge i hi, coord_proj,
            ite_eq_right (fun h ↦ Nat.not_le_of_lt (Finset.mem_range.mp (hAN h)) hi), sub_zero])
          hC_ge d (α : 𝕜)]; exact hKb_le N _
    have hsubB : ‖((α : ℝ) : 𝕜) • b.unsignedIndicatorSum C‖ ≤ K_tail * C_sg * ‖x‖ :=
      semiGreedy_step hX hKt0 hsg rfl
        ((b.isGreedySet_iff y A).mpr fun n hn k hk ↦ by
          simp only [y, map_add, map_smul, coord_uind,
            ite_eq_right (Finset.disjoint_right.mp hCA hn), smul_eq_mul, mul_zero, add_zero]
          by_cases hkC : k ∈ C
          · simp only [ite_eq_left hkC, hcoord_ge k (hC_ge k hkC), zero_add, mul_one,
              RCLike.norm_ofReal, abs_of_nonneg hα_nn]; exact hα_in n hn
          · simp only [ite_eq_right hkC, mul_zero, add_zero]; exact hAg' n hn k hk)
        ((sigmaError_le hX C (fun _ ↦ (α : 𝕜)) hCc).trans_eq <| by
          rw [show ∑ n ∈ C, (α : 𝕜) • b n = ((α : ℝ) : 𝕜) • b.unsignedIndicatorSum C by
            rw [unsignedIndicatorSum_def, Finset.smul_sum]]
          dsimp only [y]; rw [add_sub_cancel_right]) fun a ↦ by
        rw [← tail_sub_span_eq hcoord_ge (fun a ha ↦ Finset.mem_range.mp (hAN ha)) hC_ge a (α : 𝕜)]
        exact hKb.norm_sub_partialSum_le_of_isPSubadditiveNorm hX hp N _
    have h2 : ‖y‖ ≤ (1 + (1 + K_b ^ p) * C_sg ^ p) ^ (1 / p) * ‖x‖ := by
      have hroot := add_rpow_norm_le hX hp zero_le_one (mul_pos hKt0 hsg0).le (hX.norm_nonneg x)
        (by rw [one_mul]) hsubB
      rwa [Real.one_rpow, Real.mul_rpow hKt0.le hsg0.le, ← Real.rpow_mul (add_nonneg zero_le_one
        (Real.rpow_nonneg hKb0.le p)), one_div_mul_cancel hp.pos.ne', Real.rpow_one] at hroot
    exact (hsubA.trans (mul_le_mul_of_nonneg_left h2 (mul_pos hKb0 hsg0).le)).trans_eq
      (by dsimp only [C_q]; ring)
  refine (b.isQuasiGreedyWith_iff _).mpr ⟨hCq0, fun m x ↦ gammaError_le_of hX fun A _ hAg ↦ ?_⟩
  have hAN : ∀ N ≥ A.sup id + 1, A ⊆ Finset.range N := fun N hN a ha ↦
    Finset.mem_range.mpr (lt_of_le_of_lt (Finset.le_sup (f := id) ha) (by omega))
  have htSN := hKb.tendsto_partialSum hX x; have hcn := hp.continuous_norm hX
  have hev : ∀ᶠ N in atTop, ‖b.partialSum N x - b.proj A x‖ ≤ C_q * ‖b.partialSum N x‖ :=
    eventually_atTop.mpr ⟨A.sup id + 1, fun N hN ↦ by
      rw [← show b.proj A (b.partialSum N x) = b.proj A x from eq_of_coord_eq b fun i ↦ by
        simp only [coord_proj, coord_pSum]; by_cases hi : i ∈ A
        · simp [hi, Finset.mem_range.mp (hAN N hN hi)]
        · simp [hi]]
      exact hfin N (b.partialSum N x) A
        (eq_of_coord_eq b fun i ↦ by simp only [coord_pSum]; split_ifs <;> rfl) (hAN N hN)
        ((b.isGreedySet_iff _ _).mpr fun n hn k hk ↦ by
          rw [coord_pSum, coord_pSum, ite_eq_left (Finset.mem_range.mp (hAN N hN hn))]
          split_ifs; · exact (b.isGreedySet_iff x A).mp hAg n hn k hk
          · rw [norm_zero]; exact norm_nonneg _)⟩
  exact le_of_tendsto_of_tendsto ((hcn.tendsto _).comp <| (hX.tendsto_iff_norm_sub_tendsto).mpr <|
    ((hX.tendsto_iff_norm_sub_tendsto).mp htSN).congr fun N ↦ by congr 1; abel)
    ((hcn.tendsto x |>.comp htSN).const_mul C_q) hev

/-- Exact Banach (`p = 1`) specialization of the super-democracy bound for a semi-greedy
Schauder basis. -/
theorem IsSchauderWith.isSuperDemocraticWith_of_isSemiGreedyWith_banach
    {b : MarkushevichBasis 𝕜 X} {K K_b C_sg : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X 1)
    (hKb : b.IsSchauderWith K_b) (hsg : b.IsSemiGreedyWith C_sg) :
    b.IsSuperDemocraticWith (K_b * (1 + K_b) * C_sg ^ 2) := by
  simpa only [Real.rpow_one, div_one] using hKb.isSuperDemocraticWith_of_isSemiGreedyWith hX hp hsg

/-- Exact Banach (`p = 1`) specialization of the quasi-greediness bound for a semi-greedy
Schauder basis. -/
theorem IsSchauderWith.isQuasiGreedyWith_of_isSemiGreedyWith_banach
    {b : MarkushevichBasis 𝕜 X} {K K_b C_sg : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hp : NormedSpace.IsPSubadditiveNorm X 1)
    (hKb : b.IsSchauderWith K_b) (hsg : b.IsSemiGreedyWith C_sg) :
    b.IsQuasiGreedyWith (K_b * C_sg * (1 + (1 + K_b) * C_sg)) := by
  simpa only [Real.rpow_one, div_one] using hKb.isQuasiGreedyWith_of_isSemiGreedyWith hX hp hsg

/-- **Semi-Greedy Schauder Characterization**:
in any quasi-Banach space, a Schauder basis is semi-greedy if and only if it is quasi-greedy and
super-democratic. -/
theorem IsSchauder.isSemiGreedy_iff {b : MarkushevichBasis 𝕜 X} {K : ℝ}
    (hX : NormedSpace.IsQuasiNormedSpace 𝕜 X K) (hS : b.IsSchauder) :
    b.IsSemiGreedy ↔ b.IsQuasiGreedy ∧ b.IsSuperDemocratic := by
  obtain ⟨hc₁, hlo, hhi⟩ := aoki_bounds hX
  let hX' := WithRenorm.isQuasiNormedSpace_aokiRolewicz (𝕜 := 𝕜) hX
  let hp' := WithRenorm.isPSubadditiveNorm_aokiRolewicz (𝕜 := 𝕜) hX
  let b' := WithRenorm.transferBasis _ hX b hc₁ one_pos hlo hhi
  rw [← WithRenorm.isSemiGreedy_iff hX b hc₁ one_pos hlo hhi hX',
    ← WithRenorm.isQuasiGreedy_iff hX b hc₁ one_pos hlo hhi hX',
    ← WithRenorm.isSuperDemocratic_iff hX b hc₁ one_pos hlo hhi]
  obtain ⟨_, hKb⟩ := b'.isSchauder_iff.mp ((WithRenorm.isSchauder_iff ..).mpr hS)
  exact ⟨fun hsg ↦ let ⟨_, hCsg⟩ := b'.isSemiGreedy_iff.mp hsg
      ⟨b'.isQuasiGreedy_iff.mpr ⟨_, hKb.isQuasiGreedyWith_of_isSemiGreedyWith hX' hp' hCsg⟩,
       b'.isSuperDemocratic_iff.mpr
        ⟨_, hKb.isSuperDemocraticWith_of_isSemiGreedyWith hX' hp' hCsg⟩⟩,
    fun ⟨hq, hsd⟩ ↦ let ⟨_, hCq⟩ := b'.isQuasiGreedy_iff.mp hq
      let ⟨_, hCsd⟩ := b'.isSuperDemocratic_iff.mp hsd
      b'.isSemiGreedy_iff.mpr ⟨_, hCq.isSemiGreedyWith_of_isSuperDemocraticWith hX' hp' hCsd⟩⟩
end SemiGreedy
end MarkushevichBasis
end GreedyBasis
