module

public import PaperLib.Analysis.NonlinearKineticDecoupling.ParaboloidLatticeAvg

/-!
# Multilinear Paraboloid Decoupling via Scale Iteration

Iterates the weighted lattice-average transitions over squaring scales $N_k = N^{2^k}$ to obtain
quantitative exponent improvements for uniformly $\nu$-transverse caps on the standard elliptic
paraboloid in $\mathbb{R}^{m + 1}$ ($m \ge 1$).

## Main declarations

- `MeasureTheory.multilinear_parab_decoupling_of_std`: multilinear $L^p$ paraboloid decoupling
  improvement at dyadic refinement scales $2^{j_0} \cdot 2^r$ for $m \ge 1$ and
  $2 \le p \le 2(m + 2) / m$.
- `MeasureTheory.multilinear_parab_decoupling_latticeAvg`: weighted $L^2$ lattice-average
  strengthening of `multilinear_parab_decoupling_of_std` at scale $2^{j_0}$.
-/

@[expose] public section

namespace MeasureTheory

open FourierTransform
open scoped ENNReal NNReal SchwartzMap

/-! ### Section 2: Dyadic Cap Grouping, Scale Iteration, and Multilinear Decoupling -/

section MultilinearDecoupling

private def parabCastIdx {m M₁ M₂ : ℕ} (h : M₁ = M₂) (idx : ParabGridIdx m M₁) :
    ParabGridIdx m M₂ :=
  fun i ↦ (idx i).cast h

private lemma parabGridCenter_castIdx {m M₁ M₂ : ℕ} (h : M₁ = M₂) (idx : ParabGridIdx m M₁) :
    parabGridCenter m M₂ (parabCastIdx h idx) = parabGridCenter m M₁ idx := by
  subst h; rfl

private lemma parabGridCap_castIdx {m M₁ M₂ : ℕ} (h : M₁ = M₂) (A : ℝ) (idx : ParabGridIdx m M₁) :
    parabGridCap m M₂ A (parabCastIdx h idx) = parabGridCap m M₁ A idx := by
  subst h; rfl

private lemma parabCastIdx_injective {m M₁ M₂ : ℕ} (h : M₁ = M₂) :
    Function.Injective (parabCastIdx (m := m) h) := by
  subst h; exact Function.injective_id

private lemma parabCastIdx_val {m M₁ M₂ : ℕ} (h : M₁ = M₂) (idx : ParabGridIdx m M₁) (i : Fin m) :
    (parabCastIdx h idx i : ℕ) = (idx i : ℕ) := rfl

private lemma parabLatticeAvg_recast {m M₁ M₂ : ℕ} (h : M₁ = M₂) (p E L q : ℝ)
    (S : Fin (m + 1) → Finset (ParabGridIdx m M₁))
    (g : Fin (m + 1) → ParabGridIdx m M₂ → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
    parabLatticeAvg p E L q S (fun j α ↦ g j (parabCastIdx h α)) =
      parabLatticeAvg p E L q (fun j ↦ (S j).image (parabCastIdx h)) g := by
  subst h
  have hid : parabCastIdx (m := m) (rfl : M₁ = M₁) = id := rfl
  simp [hid]

private lemma pow_two_split {a₁ a₂ : ℕ} (h : a₁ ≤ a₂) : 2 ^ a₁ * 2 ^ (a₂ - a₁) = 2 ^ a₂ := by
  rw [← pow_add, Nat.add_sub_of_le h]

private def subcapSet {m : ℕ} (j₀ a : ℕ) (hja : j₀ ≤ a) (τ : ParabGridIdx m (2 ^ j₀)) :
    Finset (ParabGridIdx m (2 ^ a)) :=
  Finset.univ.image fun β : ParabGridIdx m (2 ^ (a - j₀)) ↦
    parabCastIdx (pow_two_split hja) (parabRefineIdx τ β)

private lemma subcapSet_center_close {m j₀ a : ℕ} (hja : j₀ ≤ a) (τ : ParabGridIdx m (2 ^ j₀))
    {γ : ParabGridIdx m (2 ^ a)} (hγ : γ ∈ subcapSet j₀ a hja τ) (i : Fin m) :
    |parabGridCenter m (2 ^ a) γ i - parabGridCenter m (2 ^ j₀) τ i| ≤
      ((2 ^ j₀ : ℕ) : ℝ)⁻¹ := by
  rcases Finset.mem_image.mp hγ with ⟨β, _, rfl⟩
  rw [parabGridCenter_castIdx, parabGridCenter_refine Nat.one_le_two_pow Nat.one_le_two_pow]
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    add_sub_cancel_left, abs_mul, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < ((2 ^ j₀ : ℕ) : ℝ))]
  calc ((2 ^ j₀ : ℕ) : ℝ)⁻¹ * |parabGridCenter m (2 ^ (a - j₀)) β i|
      ≤ ((2 ^ j₀ : ℕ) : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left
          (abs_parabGridCenter_le_one Nat.one_le_two_pow β i) (by positivity)
    _ = ((2 ^ j₀ : ℕ) : ℝ)⁻¹ := mul_one _

private lemma subcapSet_refine {m j₀ a₁ a₂ : ℕ} (h₁ : j₀ ≤ a₁) (ha : a₁ ≤ a₂)
    (τ : ParabGridIdx m (2 ^ j₀)) :
    (subcapSet j₀ a₁ h₁ τ ×ˢ (Finset.univ : Finset (ParabGridIdx m (2 ^ (a₂ - a₁))))).image
        (fun p ↦ parabCastIdx (pow_two_split ha) (parabRefineIdx p.1 p.2)) =
      subcapSet j₀ a₂ (h₁.trans ha) τ := by
  have hd : 2 ^ (a₁ - j₀) * 2 ^ (a₂ - a₁) = 2 ^ (a₂ - j₀) := by
    rw [← pow_add]; congr 1; omega
  ext γ
  simp only [subcapSet, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true, true_and,
    Prod.exists]
  constructor
  · rintro ⟨_, β, ⟨δ, rfl⟩, rfl⟩
    refine ⟨parabCastIdx hd (parabRefineIdx δ β), ?_⟩
    funext i; apply Fin.ext
    simp only [parabCastIdx_val, parabRefineIdx_val]
    rw [← hd]; ring
  · rintro ⟨η, rfl⟩
    let e := parabRefineEquiv m (2 ^ (a₁ - j₀)) (2 ^ (a₂ - a₁)) (pow_pos zero_lt_two _)
    let p := e.symm (parabCastIdx hd.symm η)
    refine ⟨parabCastIdx (pow_two_split h₁) (parabRefineIdx τ p.1), p.2, ⟨p.1, rfl⟩, ?_⟩
    have hp : parabRefineIdx p.1 p.2 = parabCastIdx hd.symm η := by
      have h := e.apply_symm_apply (parabCastIdx hd.symm η)
      exact (parabRefineEquiv_apply (pow_pos zero_lt_two _) p).symm.trans h
    funext i; apply Fin.ext
    have hpi : (p.1 i : ℕ) * 2 ^ (a₂ - a₁) + (p.2 i : ℕ) = (η i : ℕ) := by
      have := congrArg (fun f : ParabGridIdx m _ ↦ (f i : ℕ)) hp
      simpa [parabRefineIdx_val, parabCastIdx_val] using this
    simp only [parabCastIdx_val, parabRefineIdx_val]
    rw [← hpi, ← hd]; ring

private lemma sum_subcapSet_group {m j₀ a₁ a₂ : ℕ} (h₁ : j₀ ≤ a₁) (ha : a₁ ≤ a₂)
    (τ : ParabGridIdx m (2 ^ j₀)) {M : Type*} [AddCommMonoid M]
    (F : ParabGridIdx m (2 ^ a₂) → M) :
    ∑ α ∈ subcapSet j₀ a₁ h₁ τ, ∑ β : ParabGridIdx m (2 ^ (a₂ - a₁)),
        F (parabCastIdx (pow_two_split ha) (parabRefineIdx α β)) =
      ∑ γ ∈ subcapSet j₀ a₂ (h₁.trans ha) τ, F γ := by
  rw [← Finset.sum_product']
  have hinj : Function.Injective (fun p : ParabGridIdx m (2 ^ a₁) × ParabGridIdx m (2 ^ (a₂ - a₁)) ↦
      parabCastIdx (pow_two_split ha) (parabRefineIdx p.1 p.2)) :=
    (parabCastIdx_injective _).comp
      (parabRefineEquiv m (2 ^ a₁) (2 ^ (a₂ - a₁)) (pow_pos zero_lt_two _)).injective
  rw [← Finset.sum_image (f := F) (fun _ _ _ _ h ↦ hinj h), subcapSet_refine h₁ ha τ]

private lemma sum_subcapSet_eq_univ_refine {M : Type*} [AddCommMonoid M]
    {m j₀ r a : ℕ} (ha : j₀ + r = a) (hja : j₀ ≤ a) (τ : ParabGridIdx m (2 ^ j₀))
    (F : ParabGridIdx m (2 ^ a) → M) :
    ∑ γ ∈ subcapSet j₀ a hja τ, F γ =
      ∑ θ : ParabGridIdx m (2 ^ r),
        F (parabCastIdx (by rw [← pow_add, ha]) (parabRefineIdx τ θ)) := by
  have hmul : 2 ^ j₀ * 2 ^ r = 2 ^ a := by rw [← pow_add, ha]
  have hr_eq : a - j₀ = r := by omega
  let e : ParabGridIdx m (2 ^ r) → ParabGridIdx m (2 ^ a) :=
    fun θ ↦ parabCastIdx hmul (parabRefineIdx τ θ)
  have hinj : Function.Injective e := fun θ₁ θ₂ h ↦ by
    have h1 := (parabRefineEquiv m (2 ^ j₀) (2 ^ r) (pow_pos zero_lt_two r)).injective
      (a₁ := (τ, θ₁)) (a₂ := (τ, θ₂))
      (by simpa [parabRefineEquiv_apply] using parabCastIdx_injective hmul h)
    exact congrArg Prod.snd h1
  have himg : Finset.univ.image e = subcapSet j₀ a hja τ := by
    ext γ; simp only [subcapSet, Finset.mem_image, Finset.mem_univ, true_and, e]
    constructor
    · rintro ⟨θ, rfl⟩
      refine ⟨parabCastIdx (by rw [hr_eq]) θ, ?_⟩
      funext i; apply Fin.ext; simp [parabCastIdx_val, parabRefineIdx_val, hr_eq]
    · rintro ⟨β, rfl⟩
      refine ⟨parabCastIdx (by rw [hr_eq]) β, ?_⟩
      funext i; apply Fin.ext; simp [parabCastIdx_val, parabRefineIdx_val, hr_eq]
  rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ hinj h)]

private noncomputable def groupCaps {m a₁ a₂ : ℕ} (ha : a₁ ≤ a₂)
    (g : ParabGridIdx m (2 ^ a₂) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (α : ParabGridIdx m (2 ^ a₁)) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
  ∑ δ : ParabGridIdx m (2 ^ (a₂ - a₁)),
    g (parabCastIdx (pow_two_split ha) (parabRefineIdx α δ))

private lemma groupCaps_refl {m a : ℕ}
    (g : ParabGridIdx m (2 ^ a) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (α : ParabGridIdx m (2 ^ a)) :
    groupCaps le_rfl g α = g α := by
  have h0 : 2 ^ (a - a) = 1 := by simp
  let δ₀ : ParabGridIdx m (2 ^ (a - a)) := fun _ ↦ ⟨0, by omega⟩
  have huniv : (Finset.univ : Finset (ParabGridIdx m (2 ^ (a - a)))) = {δ₀} := by
    ext δ; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; apply Fin.ext; dsimp only [δ₀]; have := (δ i).isLt; omega
  rw [groupCaps, huniv, Finset.sum_singleton]
  congr 1; funext i; apply Fin.ext
  simp only [parabCastIdx_val, parabRefineIdx_val, h0, Nat.mul_one, δ₀, add_zero]

private lemma groupCaps_trans {m a₁ a₂ a₃ : ℕ} (h₁ : a₁ ≤ a₂) (h₂ : a₂ ≤ a₃)
    (g : ParabGridIdx m (2 ^ a₃) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (α : ParabGridIdx m (2 ^ a₁)) :
    groupCaps (h₁.trans h₂) g α =
      ∑ β : ParabGridIdx m (2 ^ (a₂ - a₁)),
        groupCaps h₂ g (parabCastIdx (pow_two_split h₁) (parabRefineIdx α β)) := by
  have hd : 2 ^ (a₂ - a₁) * 2 ^ (a₃ - a₂) = 2 ^ (a₃ - a₁) := by
    rw [← pow_add]; congr 1; omega
  let e := (parabRefineEquiv m (2 ^ (a₂ - a₁)) (2 ^ (a₃ - a₂)) (pow_pos zero_lt_two _)).trans
    (Equiv.ofBijective (parabCastIdx hd)
      ⟨parabCastIdx_injective hd, fun x ↦ ⟨parabCastIdx hd.symm x, by
        funext i; apply Fin.ext; rfl⟩⟩)
  rw [groupCaps, ← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [groupCaps]
  refine Finset.sum_congr rfl fun δ _ ↦ ?_
  congr 1; funext i; apply Fin.ext
  have he_val : (e (β, δ) i : ℕ) = (β i : ℕ) * 2 ^ (a₃ - a₂) + (δ i : ℕ) := by
    change (parabCastIdx hd (parabRefineIdx β δ) i : ℕ) = _
    rw [parabCastIdx_val, parabRefineIdx_val]
  simp only [parabCastIdx_val, parabRefineIdx_val, he_val]
  rw [← hd]; ring

private lemma groupCaps_supp {m j₀ a₁ a₂ : ℕ} (h₁ : j₀ ≤ a₁) (ha : a₁ ≤ a₂)
    (τ : ParabGridIdx m (2 ^ j₀))
    (g : ParabGridIdx m (2 ^ a₂) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : ∀ γ ∈ subcapSet j₀ a₂ (h₁.trans ha) τ, Function.support
      ((𝓕 (g γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ a₂) 2 γ) :
    ∀ α ∈ subcapSet j₀ a₁ h₁ τ, Function.support
      ((𝓕 (groupCaps ha g α) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ a₁) 2 α := by
  intro α hα ξ hξ
  rw [Function.mem_support, groupCaps, FourierTransform.fourier_sum, sum_apply] at hξ
  have hex : ∃ δ : ParabGridIdx m (2 ^ (a₂ - a₁)),
      (𝓕 (g (parabCastIdx (pow_two_split ha) (parabRefineIdx α δ))) :
        𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) ξ ≠ 0 := by
    by_contra hall; push Not at hall
    exact hξ (Finset.sum_eq_zero fun δ _ ↦ hall δ)
  obtain ⟨δ, hδ⟩ := hex
  have hmem : parabCastIdx (pow_two_split ha) (parabRefineIdx α δ) ∈
      subcapSet j₀ a₂ (h₁.trans ha) τ := by
    rw [← subcapSet_refine h₁ ha τ]
    exact Finset.mem_image.mpr ⟨(α, δ), Finset.mem_product.mpr ⟨hα, Finset.mem_univ _⟩, rfl⟩
  have hcap := hsupp _ hmem hδ
  rw [parabGridCap_castIdx] at hcap
  exact parabGridCap_refine_subset Nat.one_le_two_pow Nat.one_le_two_pow (by norm_num) α δ hcap

private lemma groupCaps_decouple {m j₀ a₁ a₂ : ℕ} (h₁ : j₀ ≤ a₁) (ha : a₁ ≤ a₂)
    {p D : ℝ} (hp : 0 < p)
    (hdec : StdParabDecoupling m p 2 (2 ^ (a₂ - a₁)) D) (τ : ParabGridIdx m (2 ^ j₀))
    (g : ParabGridIdx m (2 ^ a₂) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ))
    (hsupp : ∀ γ ∈ subcapSet j₀ a₂ (h₁.trans ha) τ, Function.support
      ((𝓕 (g γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ a₂) 2 γ) :
    (∑ α ∈ subcapSet j₀ a₁ h₁ τ,
        eLpNorm (groupCaps ha g α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal D *
        (∑ γ ∈ subcapSet j₀ a₂ (h₁.trans ha) τ,
          eLpNorm (g γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hα : ∀ α ∈ subcapSet j₀ a₁ h₁ τ,
      eLpNorm (groupCaps ha g α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
        ENNReal.ofReal D ^ (2 : ℝ) *
          ∑ δ : ParabGridIdx m (2 ^ (a₂ - a₁)),
            eLpNorm (g (parabCastIdx (pow_two_split ha) (parabRefineIdx α δ)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
    intro α hα
    have hcoe : (groupCaps ha g α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
        ∑ δ : ParabGridIdx m (2 ^ (a₂ - a₁)),
          (g (parabCastIdx (pow_two_split ha) (parabRefineIdx α δ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
      ext x; simp [groupCaps, Finset.sum_apply]
    rw [hcoe]
    have hresc := parabRescale_decoupling Nat.one_le_two_pow Nat.one_le_two_pow hp hdec α
      (fun δ ↦ g (parabCastIdx (pow_two_split ha) (parabRefineIdx α δ))) fun δ ξ hξ ↦ by
        have hmem : parabCastIdx (pow_two_split ha) (parabRefineIdx α δ) ∈
            subcapSet j₀ a₂ (h₁.trans ha) τ := by
          rw [← subcapSet_refine h₁ ha τ]
          exact Finset.mem_image.mpr ⟨(α, δ), Finset.mem_product.mpr ⟨hα, Finset.mem_univ _⟩, rfl⟩
        have hc := hsupp _ hmem hξ
        rwa [parabGridCap_castIdx] at hc
    have hsq := ENNReal.rpow_le_rpow hresc zero_le_two
    rwa [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  have hsum : ∑ α ∈ subcapSet j₀ a₁ h₁ τ,
        eLpNorm (groupCaps ha g α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ) ≤
      ENNReal.ofReal D ^ (2 : ℝ) *
        ∑ γ ∈ subcapSet j₀ a₂ (h₁.trans ha) τ,
          eLpNorm (g γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ) := by
    refine (Finset.sum_le_sum hα).trans_eq ?_
    rw [← Finset.mul_sum, sum_subcapSet_group h₁ ha τ
      (F := fun γ ↦ eLpNorm (g γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
        (ENNReal.ofReal p) volume ^ (2 : ℝ))]
  have hhalf := ENNReal.rpow_le_rpow hsum (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at hhalf

private lemma parab_iter_step_multilinear {m : ℕ} (hm : 1 ≤ m)
    {p α C₀ ν η : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hα : 0 < α) (hC₀ : 0 < C₀) (hν : 0 < ν) (hη : 0 < η)
    (hdec : ∀ k : ℕ, StdParabDecoupling m p 2 (2 ^ k) (C₀ * ((2 ^ k : ℕ) : ℝ) ^ α))
    (s : ℕ) :
    let E_t : ℕ → ℝ := fun t ↦ 2 + 4 * ((m : ℝ) + 2) * (t : ℝ)
    ∀ t : ℕ, t ≤ s →
      ∃ C_t : ℝ, 0 < C_t ∧
        ∀ (j₀ b : ℕ) (hjb : j₀ ≤ b)
          (τ : Fin (m + 1) → ParabGridIdx m (2 ^ j₀)),
          (∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
            (∀ j i, |c j i - parabGridCenter m (2 ^ j₀) (τ j) i| ≤ ((2 ^ j₀ : ℕ) : ℝ)⁻¹) →
            ν ≤ |(paraboloidNormalMatrix c).det|) →
        ∀ g_s : Fin (m + 1) → ParabGridIdx m (2 ^ (2 ^ s * b)) →
            𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
          let hjs : j₀ ≤ 2 ^ s * b :=
            hjb.trans (Nat.le_mul_of_pos_left b (pow_pos zero_lt_two s))
          let hjt : j₀ ≤ 2 ^ (s - t) * b :=
            hjb.trans (Nat.le_mul_of_pos_left b (pow_pos zero_lt_two (s - t)))
          let hts : 2 ^ (s - t) * b ≤ 2 ^ s * b :=
            Nat.mul_le_mul_right b (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le s t))
          (∀ j, ∀ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j), Function.support
            ((𝓕 (g_s j γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ (2 ^ s * b)) 2 γ) →
          parabLatticeAvg p (E_t t) ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) 2
              (fun j ↦ subcapSet j₀ (2 ^ (s - t) * b) hjt (τ j))
              (fun j ↦ groupCaps hts (g_s j)) ≤
            ENNReal.ofReal (C_t * ((2 ^ b : ℕ) : ℝ) ^
                (η * ((2 ^ s : ℝ) - (2 ^ (s - t) : ℝ)) +
                  α * ((2 ^ s : ℝ) - (1 + (t : ℝ) / 2) * (2 ^ (s - t) : ℝ)))) *
              (∏ j : Fin (m + 1),
                (∑ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j),
                  eLpNorm (g_s j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                    (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
                (1 / ((m : ℝ) + 1)) := by
  intro E_t
  have hp0 : 0 < p := by linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  let q : ℝ := max 2 (p * (m : ℝ) / ((m : ℝ) + 1))
  have hq2 : 2 ≤ q := le_max_left _ _
  have hq0 : 0 < q := by linarith
  have hqp : q ≤ p := max_le hp2 (by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; nlinarith)
  let κ : ℝ := if p = 2 then 0 else p * (q - 2) / (q * (p - 2))
  have hκ0 : 0 ≤ κ := by
    dsimp only [κ]; split_ifs with h
    · exact le_rfl
    · have hp_gt : 2 < p := lt_of_le_of_ne hp2 (Ne.symm h)
      exact div_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hq2))
        (mul_nonneg hq0.le (sub_nonneg.mpr hp2))
  have hκ_half : κ ≤ 1 / 2 := by
    dsimp only [κ]; split_ifs with h
    · norm_num
    · have hp_gt : 2 < p := lt_of_le_of_ne hp2 (Ne.symm h)
      rcases le_or_gt (p * (m : ℝ) / ((m : ℝ) + 1)) 2 with hqle | hqgt
      · have : q = 2 := max_eq_left hqle
        rw [this]; norm_num
      · have hq_eq : q = p * (m : ℝ) / ((m : ℝ) + 1) := max_eq_right hqgt.le
        have h1sub : 1 - p * (q - 2) / (q * (p - 2)) = 2 / ((m : ℝ) * (p - 2)) := by
          rw [hq_eq]
          field_simp [hm_pos.ne', hp0.ne', (sub_pos.mpr hp_gt).ne',
            show (m : ℝ) + 1 ≠ 0 by positivity]
          ring
        have hmp4 : (m : ℝ) * (p - 2) ≤ 4 := by
          have := (le_div_iff₀ hm_pos).mp hp_hi; linarith
        have hhalf_le : 1 / 2 ≤ 2 / ((m : ℝ) * (p - 2)) := by
          rw [div_le_div_iff₀ zero_lt_two (mul_pos hm_pos (sub_pos.mpr hp_gt))]; linarith
        linarith
  have hκ1 : κ ≤ 1 := hκ_half.trans (by norm_num)
  have hinterp : 1 / q = (1 - κ) / 2 + κ / p := by
    dsimp only [κ]; split_ifs with h
    · have hq_eq : q = 2 := max_eq_left (by
        rw [h, div_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 1)]; linarith)
      rw [hq_eq]; norm_num
    · have hp_gt : 2 < p := lt_of_le_of_ne hp2 (Ne.symm h)
      field_simp [hq0.ne', hp0.ne', (sub_pos.mpr hp_gt).ne']; ring
  intro t
  induction t with
  | zero =>
    intro _
    let C₀' : ℝ := (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) *
      (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)
    refine ⟨C₀', by positivity, ?_⟩
    intro j₀ b hjb τ _ g_s hjs hjt hts hsupp
    have hL_pos : (0 : ℝ) < ((2 ^ (2 ^ s * b) : ℕ) : ℝ) := by positivity
    have h1 := parabLatticeAvg_l2_to_lq (m := m) (E := E_t 0) hp0
      (by dsimp only [E_t]; norm_num) hL_pos hp2
      (fun j ↦ subcapSet j₀ (2 ^ (s - 0) * b) hjt (τ j)) (fun j ↦ groupCaps hts (g_s j))
    have h2 := parabLatticeAvg_lp_to_global (m := m) (E := E_t 0) hp2
      (by dsimp only [E_t]; norm_num) hL_pos
      (fun j ↦ subcapSet j₀ (2 ^ (s - 0) * b) hjt (τ j)) (fun j ↦ groupCaps hts (g_s j))
    refine (h1.trans (mul_le_mul_right h2 _)).trans_eq ?_
    simp only [Nat.sub_zero, sub_self, mul_zero, Nat.cast_zero, zero_div, add_zero, one_mul,
      Real.rpow_zero, mul_one]
    simp_rw [groupCaps_refl]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  | succ t ih =>
    intro ht1
    obtain ⟨C_t, hC_t_pos, hIH⟩ := ih (Nat.le_of_succ_le ht1)
    have hE_t_ge2 : 2 ≤ E_t t := by
      dsimp only [E_t]; linarith [show (0 : ℝ) ≤ 4 * ((m : ℝ) + 2) * (t : ℝ) by positivity]
    have hE_t1_ge2 : 2 ≤ E_t (t + 1) := by
      dsimp only [E_t]
      linarith [show (0 : ℝ) ≤ 4 * ((m : ℝ) + 2) * ((t + 1 : ℕ) : ℝ) by positivity]
    have hE_step : E_t (t + 1) = E_t t + 4 * ((m : ℝ) + 2) := by
      dsimp only [E_t]; push_cast; ring
    obtain ⟨C_inf, hC_inf_pos, hinf⟩ :=
      parabLatticeAvg_inflate hm hp2 hp_hi (by linarith : 0 ≤ E_t t) hν hη
    obtain ⟨C_orth, hC_orth_pos, horth⟩ := parabLatticeAvg_l2_orthog (m := m) hp0 hE_t_ge2
    let C_l2q : ℝ := (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / q))
    let C_lp : ℝ := (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)
    let C_next : ℝ := C_l2q * C_inf * (C_orth * C_t) ^ (1 - κ) * (C_lp * C₀) ^ κ
    refine ⟨C_next, by dsimp only [C_next, C_l2q, C_lp]; positivity, ?_⟩
    intro j₀ b hjb τ htrans g_s hjs hjt1 hts1 hsupp
    set k : ℕ := s - (t + 1)
    have hst_eq : s - t = k + 1 := by omega
    have hN_sq : ((2 ^ (2 ^ k * b) : ℕ) : ℝ) ^ 2 = ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) := by
      have hnat : (2 ^ (2 ^ k * b)) ^ 2 = 2 ^ (2 ^ (s - t) * b) := by
        rw [← pow_mul, hst_eq, pow_succ]; congr 1; ring
      exact_mod_cast hnat
    have hpow_k : 2 ^ k * b ≤ 2 ^ (s - t) * b :=
      Nat.mul_le_mul_right b (Nat.pow_le_pow_right zero_lt_two (by omega))
    have hsub_k : 2 ^ (s - t) * b - 2 ^ k * b = 2 ^ k * b := by
      have hnat : 2 ^ (s - t) * b = 2 ^ k * b + 2 ^ k * b := by rw [hst_eq, pow_succ]; ring
      omega
    have hjt : j₀ ≤ 2 ^ (s - t) * b :=
      hjb.trans (Nat.le_mul_of_pos_left b (pow_pos zero_lt_two _))
    have hts : 2 ^ (s - t) * b ≤ 2 ^ s * b :=
      Nat.mul_le_mul_right b (Nat.pow_le_pow_right zero_lt_two (Nat.sub_le s t))
    let S_k := fun j ↦ subcapSet j₀ (2 ^ k * b) hjt1 (τ j)
    let g_k := fun j ↦ groupCaps hts1 (g_s j)
    let G : ℝ≥0∞ := (∏ j : Fin (m + 1),
      (∑ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j),
        eLpNorm (g_s j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
          (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1))
    have hN_pos : (0 : ℝ) < ((2 ^ (2 ^ k * b) : ℕ) : ℝ) := by positivity
    have hN_sq_pos : (0 : ℝ) < ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) := by positivity
    have h1 : parabLatticeAvg p (E_t (t + 1)) ((2 ^ (2 ^ k * b) : ℕ) : ℝ) 2 S_k g_k ≤
        ENNReal.ofReal C_l2q *
          parabLatticeAvg p (E_t (t + 1)) ((2 ^ (2 ^ k * b) : ℕ) : ℝ) q S_k g_k :=
      parabLatticeAvg_l2_to_lq hp0 hE_t1_ge2 hN_pos hq2 S_k g_k
    have h2 : parabLatticeAvg p (E_t (t + 1)) ((2 ^ (2 ^ k * b) : ℕ) : ℝ) q S_k g_k ≤
        ENNReal.ofReal (C_inf * ((2 ^ (2 ^ k * b) : ℕ) : ℝ) ^ η) *
          parabLatticeAvg p (E_t t) ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) q S_k g_k := by
      rw [hE_step, ← hN_sq]
      exact hinf Nat.one_le_two_pow S_k g_k
        (fun j α hα ↦ groupCaps_supp hjt1 hts1 (τ j) (g_s j) (hsupp j) α hα)
        (fun θ hθ ↦ htrans (fun j ↦ parabGridCenter m (2 ^ (2 ^ k * b)) (θ j))
          (fun j i ↦ subcapSet_center_close hjt1 (τ j) (hθ j) i))
    have h3 := parabLatticeAvg_holder_interp (m := m) (E := E_t t) hp2 hN_sq_pos hq2 hqp
      hκ0 hκ1 hinterp S_k g_k
    have h4 : parabLatticeAvg p (E_t t) ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) 2 S_k g_k ≤
        ENNReal.ofReal (C_orth * C_t * ((2 ^ b : ℕ) : ℝ) ^
          (η * ((2 ^ s : ℝ) - (2 ^ (s - t) : ℝ)) +
            α * ((2 ^ s : ℝ) - (1 + (t : ℝ) / 2) * (2 ^ (s - t) : ℝ)))) * G := by
      have hcast_eq : 2 ^ (2 ^ k * b) * 2 ^ (2 ^ (s - t) * b - 2 ^ k * b) = 2 ^ (2 ^ (s - t) * b) :=
        pow_two_split hpow_k
      let g_next : Fin (m + 1) →
          ParabGridIdx m (2 ^ (2 ^ k * b) * 2 ^ (2 ^ (s - t) * b - 2 ^ k * b)) →
          𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
        fun j γ ↦ groupCaps hts (g_s j) (parabCastIdx hcast_eq γ)
      have hgk_eq : g_k = fun j α ↦ ∑ β : ParabGridIdx m (2 ^ (2 ^ (s - t) * b - 2 ^ k * b)),
          g_next j (parabRefineIdx α β) := by
        funext j α; exact groupCaps_trans hpow_k hts (g_s j) α
      have hL_eq : ((2 ^ (2 ^ k * b) * 2 ^ (2 ^ (s - t) * b - 2 ^ k * b) : ℕ) : ℝ) =
          ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) := by exact_mod_cast hcast_eq
      rw [hgk_eq, ← hL_eq]
      have ho := horth (N₁ := 2 ^ (2 ^ k * b)) (N₂ := 2 ^ (2 ^ (s - t) * b - 2 ^ k * b))
        Nat.one_le_two_pow Nat.one_le_two_pow S_k g_next fun j α β hα ξ hξ ↦ by
          have hmem : parabCastIdx hcast_eq (parabRefineIdx α β) ∈
              subcapSet j₀ (2 ^ (s - t) * b) hjt (τ j) := by
            rw [← subcapSet_refine hjt1 hpow_k (τ j)]
            exact Finset.mem_image.mpr ⟨(α, β), Finset.mem_product.mpr ⟨hα, Finset.mem_univ _⟩, rfl⟩
          have hc := groupCaps_supp hjt hts (τ j) (g_s j) (hsupp j) _ hmem hξ
          rwa [parabGridCap_castIdx] at hc
      refine ho.trans ?_
      rw [hL_eq, parabLatticeAvg_recast hcast_eq]
      have himg : (fun j ↦ ((S_k j ×ˢ (Finset.univ :
            Finset (ParabGridIdx m (2 ^ (2 ^ (s - t) * b - 2 ^ k * b))))).image
            (fun p ↦ parabRefineIdx p.1 p.2)).image (parabCastIdx hcast_eq)) =
          fun j ↦ subcapSet j₀ (2 ^ (s - t) * b) hjt (τ j) := by
        funext j; rw [Finset.image_image]; exact subcapSet_refine hjt1 hpow_k (τ j)
      rw [himg]
      refine (mul_le_mul_right (hIH j₀ b hjb τ htrans g_s hsupp) _).trans_eq ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul hC_orth_pos.le]; congr 2; ring
    have h5 : parabLatticeAvg p (E_t t) ((2 ^ (2 ^ (s - t) * b) : ℕ) : ℝ) p S_k g_k ≤
        ENNReal.ofReal (C_lp * C₀ * ((2 ^ (2 ^ s * b - 2 ^ k * b) : ℕ) : ℝ) ^ α) * G := by
      have hlp := parabLatticeAvg_lp_to_global hp2 hE_t_ge2 hN_sq_pos S_k g_k
      refine hlp.trans ?_
      have hd_j : ∀ j, (∑ α ∈ S_k j,
            eLpNorm (g_k j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C₀ * ((2 ^ (2 ^ s * b - 2 ^ k * b) : ℕ) : ℝ) ^ α) *
            (∑ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j),
              eLpNorm (g_s j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun j ↦
        groupCaps_decouple hjt1 hts1 hp0 (hdec (2 ^ s * b - 2 ^ k * b)) (τ j)
          (g_s j) (hsupp j)
      refine (mul_le_mul_right (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hd_j j)
        (by positivity)) _).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity], ENNReal.rpow_one,
        ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2; dsimp only [C_lp]; ring
    have hcomb : parabLatticeAvg p (E_t (t + 1)) ((2 ^ (2 ^ k * b) : ℕ) : ℝ) 2 S_k g_k ≤
        ENNReal.ofReal (C_next *
          ((2 ^ b : ℕ) : ℝ) ^ (η * (2 ^ k : ℝ) +
            (1 - κ) * (η * ((2 ^ s : ℝ) - (2 ^ (s - t) : ℝ)) +
              α * ((2 ^ s : ℝ) - (1 + (t : ℝ) / 2) * (2 ^ (s - t) : ℝ))) +
            κ * (α * ((2 ^ s : ℝ) - (2 ^ k : ℝ))))) * G := by
      have hpow_b : ∀ d : ℕ, ((2 ^ (d * b) : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) ^ (d : ℝ) := fun d ↦ by
        rw [mul_comm, pow_mul, Nat.cast_pow, Real.rpow_natCast]
      have hsub_b : ((2 ^ (2 ^ s * b - 2 ^ k * b) : ℕ) : ℝ) =
          ((2 ^ b : ℕ) : ℝ) ^ ((2 ^ s : ℝ) - (2 ^ k : ℝ)) := by
        have hle : 2 ^ k ≤ 2 ^ s := Nat.pow_le_pow_right zero_lt_two (Nat.sub_le s (t + 1))
        rw [← Nat.sub_mul, hpow_b, Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow]; norm_num
      have hchain := h1.trans ((mul_le_mul_right h2 _).trans
        (mul_le_mul_right (mul_le_mul_right (h3.trans (mul_le_mul'
          (ENNReal.rpow_le_rpow h4 (sub_nonneg.mpr hκ1))
          (ENNReal.rpow_le_rpow h5 hκ0))) _) _))
      refine hchain.trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hκ1),
        ENNReal.mul_rpow_of_nonneg _ _ hκ0, mul_mul_mul_comm,
        ← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hκ1) hκ0, sub_add_cancel, ENNReal.rpow_one,
        ← mul_assoc, ← mul_assoc, ← mul_assoc]
      congr 1
      have hNb_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
      rw [hpow_b (2 ^ k), hsub_b,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hκ1),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hκ0,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hNb_pos.le _),
        Real.mul_rpow (by positivity) (Real.rpow_nonneg (Real.rpow_nonneg hNb_pos.le _) _),
        ← Real.rpow_mul hNb_pos.le, ← Real.rpow_mul hNb_pos.le,
        ← Real.rpow_mul hNb_pos.le, ← Real.rpow_mul hNb_pos.le]
      have h2k_cast : ((2 ^ k : ℕ) : ℝ) = (2 ^ k : ℝ) := by norm_num
      rw [h2k_cast]
      have hmerge : ((2 ^ b : ℕ) : ℝ) ^ ((2 ^ k : ℝ) * η) *
            (((2 ^ b : ℕ) : ℝ) ^ ((η * ((2 ^ s : ℝ) - (2 ^ (s - t) : ℝ)) +
              α * ((2 ^ s : ℝ) - (1 + (t : ℝ) / 2) * (2 ^ (s - t) : ℝ))) * (1 - κ)) *
            ((2 ^ b : ℕ) : ℝ) ^ (((2 ^ s : ℝ) - (2 ^ k : ℝ)) * α * κ)) =
          ((2 ^ b : ℕ) : ℝ) ^ (η * (2 ^ k : ℝ) +
            (1 - κ) * (η * ((2 ^ s : ℝ) - (2 ^ (s - t) : ℝ)) +
              α * ((2 ^ s : ℝ) - (1 + (t : ℝ) / 2) * (2 ^ (s - t) : ℝ))) +
            κ * (α * ((2 ^ s : ℝ) - (2 ^ k : ℝ)))) := by
        rw [← Real.rpow_add hNb_pos, ← Real.rpow_add hNb_pos]; congr 1; ring
      dsimp only [C_next]; rw [← hmerge]; ring
    refine hcomb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    refine mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_two_pow) ?_)
      (by dsimp only [C_next, C_l2q, C_lp]; positivity)
    have h2st : (2 ^ (s - t) : ℝ) = 2 * (2 ^ k : ℝ) := by rw [hst_eq, pow_succ]; ring
    have h2k_le : (2 ^ (s - t) : ℝ) ≤ (2 ^ s : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right zero_lt_two (Nat.sub_le s t)
    have hk_eq : (2 ^ (s - (t + 1)) : ℝ) = (2 ^ k : ℝ) := rfl
    have hη_term : 0 ≤ η * κ * ((2 ^ s : ℝ) - 2 * (2 ^ k : ℝ)) :=
      mul_nonneg (mul_nonneg hη.le hκ0) (by linarith)
    have hα_term : 0 ≤ α * (1 / 2 - κ) * ((1 + (t : ℝ)) * (2 ^ k : ℝ)) :=
      mul_nonneg (mul_nonneg hα.le (sub_nonneg.mpr hκ_half)) (by positivity)
    rw [h2st, hk_eq]; push_cast; linarith

private lemma parabLatticeAvg_init_from_coarse {m : ℕ} {p E : ℝ} (hp2 : 2 ≤ p) (hE : 0 ≤ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ {K q_nat : ℕ}, 1 ≤ K → 1 ≤ q_nat →
      ∀ (τ : Fin (m + 1) → ParabGridIdx m K)
        (S : Fin (m + 1) → Finset (ParabGridIdx m (K * q_nat)))
        (g : Fin (m + 1) → ParabGridIdx m (K * q_nat) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
        (∀ j, ∀ θ ∈ S j, Function.support
          ((𝓕 (g j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (K * q_nat) 2 θ) →
        parabLatticeAvg p (E + 2) (K : ℝ) 2 (fun j ↦ {τ j})
            (fun j _ ↦ ∑ θ ∈ S j, g j θ) ≤
          ENNReal.ofReal (C * ((K * q_nat : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
            parabLatticeAvg p E ((K * q_nat : ℕ) : ℝ) 2 S g := by
  have hp0 : 0 < p := by linarith
  obtain ⟨C_B, hC_B_pos, hB⟩ := weighted_bernstein_lq_pointwise (m + 1) hE one_lt_two
  let R₀ : ℝ := ((m : ℝ) + 4) * (2 : ℝ) ^ 2
  have hR₀_ge1 : 1 ≤ R₀ := by dsimp only [R₀]; nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
  let C_sq : ℝ := (2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) * (4 : ℝ) ^ (m + 1) * C_B * R₀ ^ (m + 1)
  have hC_sq_pos : 0 < C_sq := by dsimp only [C_sq]; positivity
  let C : ℝ := C_sq ^ (1 / 2 : ℝ)
  refine ⟨C, Real.rpow_pos_of_pos hC_sq_pos _, fun {K q_nat} hK hq_nat τ S g hsupp ↦ ?_⟩
  let L : ℕ := K * q_nat
  have hL : 1 ≤ L := Nat.mul_pos hK hq_nat
  have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hKL : (K : ℝ) ≤ (L : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right K (Nat.pos_of_ne_zero (by omega : q_nat ≠ 0))
  have hq_pos : (0 : ℤ) < (q_nat : ℤ) := by exact_mod_cast hq_nat
  let e_div : (Fin (m + 1) → ℤ) × (Fin (m + 1) → Fin q_nat) ≃ (Fin (m + 1) → ℤ) :=
    { toFun := fun p i ↦ (q_nat : ℤ) * p.1 i + (p.2 i : ℤ)
      invFun := fun n ↦ (fun i ↦ n i / (q_nat : ℤ),
        fun i ↦ ⟨(n i % (q_nat : ℤ)).toNat, by
          have hlt := Int.emod_lt_of_pos (n i) hq_pos
          have hnn := Int.emod_nonneg (n i) hq_pos.ne'
          omega⟩)
      left_inv := fun ⟨k, d⟩ ↦ by
        ext i
        · dsimp only
          have hd_lt : (d i : ℤ) < (q_nat : ℤ) := by exact_mod_cast (d i).isLt
          have hd_nn : (0 : ℤ) ≤ (d i : ℤ) := Nat.cast_nonneg _
          rw [Int.mul_add_ediv_left _ _ hq_pos.ne', Int.ediv_eq_zero_of_lt hd_nn hd_lt, add_zero]
        · dsimp only
          have hd_lt : (d i : ℤ) < (q_nat : ℤ) := by exact_mod_cast (d i).isLt
          have hd_nn : (0 : ℤ) ≤ (d i : ℤ) := Nat.cast_nonneg _
          simp only [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hd_nn hd_lt, Int.toNat_natCast]
      right_inv := fun n ↦ by
        funext i
        have hnn := Int.emod_nonneg (n i) hq_pos.ne'
        simp only [Int.toNat_of_nonneg hnn, Int.mul_ediv_add_emod] }
  have hw_le : ∀ (k : Fin (m + 1) → ℤ) (d : Fin (m + 1) → Fin q_nat)
      (x : EuclideanSpace ℝ (Fin (m + 1))),
      prodWeight E (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ) x ≤
        (2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) * prodWeight E (intPoint (L : ℝ) k) (L : ℝ) x := by
    intro k d x
    have hmono := prodWeight_mono_scale hE hK_pos hKL (intPoint (K : ℝ) (e_div (k, d))) x
    have hsym : ∀ c : EuclideanSpace ℝ (Fin (m + 1)),
        prodWeight E c (L : ℝ) x = prodWeight E x (L : ℝ) c := fun c ↦ by
      rw [prodWeight_def, prodWeight_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [abs_sub_comm]
    have hclose : ∀ i : Fin (m + 1),
        |(intPoint (K : ℝ) (e_div (k, d)) - intPoint (L : ℝ) k) i -
          (0 : EuclideanSpace ℝ (Fin (m + 1))) i| ≤ (L : ℝ) := fun i ↦ by
      simp only [WithLp.ofLp_sub, Pi.sub_apply, intPoint_apply, WithLp.ofLp_zero, Pi.zero_apply,
        sub_zero, e_div, Equiv.coe_fn_mk, Int.cast_add, Int.cast_mul, Int.cast_natCast, L,
        Nat.cast_mul]
      have heq : (K : ℝ) * ((q_nat : ℝ) * (k i : ℝ) + (d i : ℝ)) -
          (K : ℝ) * (q_nat : ℝ) * (k i : ℝ) = (K : ℝ) * (d i : ℝ) := by ring
      rw [heq, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast (d i).isLt.le) hK_pos.le
    have hge := prodWeight_ge_on_cube hE hL_pos hclose
    have hpee := prodWeight_peetre hE hL_pos x (intPoint (K : ℝ) (e_div (k, d)))
      (intPoint (L : ℝ) k)
    have hinv : (2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (-E * ((m + 1 : ℕ) : ℝ)) = 1 := by
      rw [← Real.rpow_add zero_lt_two]; simp [neg_mul]
    rw [hsym] at hmono; rw [hsym]
    calc prodWeight E (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ) x
        ≤ prodWeight E x (L : ℝ) (intPoint (K : ℝ) (e_div (k, d))) := hmono
      _ = (2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) *
            (prodWeight E x (L : ℝ) (intPoint (K : ℝ) (e_div (k, d))) *
              (2 : ℝ) ^ (-E * ((m + 1 : ℕ) : ℝ))) := by
            rw [← mul_assoc, mul_comm ((2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ))), mul_assoc, hinv,
              mul_one]
      _ ≤ (2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) *
            (prodWeight E x (L : ℝ) (intPoint (K : ℝ) (e_div (k, d))) *
              prodWeight E 0 (L : ℝ) (intPoint (K : ℝ) (e_div (k, d)) - intPoint (L : ℝ) k)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hge (prodWeight_nonneg hL_pos _ _)) (by positivity)
      _ ≤ (2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) * prodWeight E x (L : ℝ) (intPoint (L : ℝ) k) :=
            mul_le_mul_of_nonneg_left hpee (by positivity)
  have hsingle : ∀ (k : Fin (m + 1) → ℤ) (d : Fin (m + 1) → Fin q_nat) (j : Fin (m + 1)),
      ∀ θ ∈ S j,
        ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
          eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
            (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ)) ^ (2 : ℝ) ≤
        ENNReal.ofReal C_sq *
          (ENNReal.ofReal (((L : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
              (prodWeightMeasure E (intPoint (L : ℝ) k) (L : ℝ)) ^ (2 : ℝ)) := by
    intro k d j θ hθ
    let cK := intPoint (K : ℝ) (e_div (k, d))
    let cL := intPoint (L : ℝ) k
    have hpt : ∀ x : EuclideanSpace ℝ (Fin (m + 1)),
        ENNReal.ofReal (prodWeight (E + 2) cK (K : ℝ) x) * ‖g j θ x‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (prodWeight 2 cK (K : ℝ) x) *
            (ENNReal.ofReal ((2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ))) *
              (ENNReal.ofReal (C_B * (R₀ / (L : ℝ)) ^ (m + 1)) *
                eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                  (prodWeightMeasure E cL (L : ℝ)) ^ (2 : ℝ))) := fun x ↦ by
      have hbern := hB (div_pos (by positivity) hL_pos) hL_pos
        (by rw [div_mul_cancel₀ _ hL_pos.ne']; exact hR₀_ge1) cL
        (parabLift (parabGridCenter m L θ)) (g j θ)
        ((hsupp j θ hθ).trans (parabGridCap_subset_center_ball hL θ)) x
      calc ENNReal.ofReal (prodWeight (E + 2) cK (K : ℝ) x) * ‖g j θ x‖ₑ ^ (2 : ℝ)
          = ENNReal.ofReal (prodWeight 2 cK (K : ℝ) x) *
              (ENNReal.ofReal (prodWeight E cK (K : ℝ) x) * ‖g j θ x‖ₑ ^ (2 : ℝ)) := by
              rw [prodWeight_add_exp E 2 cK hK_pos x, mul_comm (prodWeight E _ _ _),
                ENNReal.ofReal_mul (prodWeight_nonneg hK_pos _ _), mul_assoc]
        _ ≤ ENNReal.ofReal (prodWeight 2 cK (K : ℝ) x) *
              (ENNReal.ofReal ((2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ)) * prodWeight E cL (L : ℝ) x) *
                ‖g j θ x‖ₑ ^ (2 : ℝ)) :=
              mul_le_mul_right (mul_le_mul_left (ENNReal.ofReal_le_ofReal (hw_le k d x)) _) _
        _ = ENNReal.ofReal (prodWeight 2 cK (K : ℝ) x) *
              (ENNReal.ofReal ((2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ))) *
                (ENNReal.ofReal (prodWeight E cL (L : ℝ) x) * ‖g j θ x‖ₑ ^ (2 : ℝ))) := by
              rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ ≤ _ := mul_le_mul_right (mul_le_mul_right hbern _) _
    have hint : eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
          (prodWeightMeasure (E + 2) cK (K : ℝ)) ^ (2 : ℝ) ≤
        ENNReal.ofReal (4 ^ (m + 1) * (K : ℝ) ^ (m + 1)) *
          (ENNReal.ofReal ((2 : ℝ) ^ (E * ((m + 1 : ℕ) : ℝ))) *
            (ENNReal.ofReal (C_B * (R₀ / (L : ℝ)) ^ (m + 1)) *
              eLpNorm (g j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure E cL (L : ℝ)) ^ (2 : ℝ))) := by
      rw [eLpNorm_prodWeightMeasure_rpow_of_continuous hK_pos zero_lt_two _ (g j θ).continuous]
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_mul_const _ (measurable_prodWeight 2 cK hK_pos).ennreal_ofReal]
      exact mul_le_mul_left (lintegral_prodWeight_le le_rfl hK_pos cK) _
    refine (mul_le_mul_right hint _).trans_eq ?_
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    rw [div_pow, div_eq_mul_inv]
    have hK_ne : (K : ℝ) ^ (m + 1) ≠ 0 := (pow_pos hK_pos _).ne'
    dsimp only [C_sq]; field_simp [hK_ne]
  have hterm : ∀ (k : Fin (m + 1) → ℤ) (d : Fin (m + 1) → Fin q_nat),
      (∏ j : Fin (m + 1),
        (∑ θ ∈ ({τ j} : Finset (ParabGridIdx m K)),
          (ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm ((∑ α ∈ S j, g j α : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
              (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ)) ^ (2 : ℝ)) ^
            (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
      ENNReal.ofReal ((C * (L : ℝ) ^ ((m : ℝ) / 2)) ^ p) *
        (∏ j : Fin (m + 1),
          (∑ α ∈ S j,
            (ENNReal.ofReal (((L : ℝ) ^ (m + 1))⁻¹) *
              eLpNorm (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure E (intPoint (L : ℝ) k) (L : ℝ)) ^ (2 : ℝ)) ^
              (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) := by
    intro k d
    have hfac : ∀ j : Fin (m + 1),
        (ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
          eLpNorm ((∑ α ∈ S j, g j α : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
            (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ)) ^ (2 : ℝ)) ^
          (1 / 2 : ℝ) ≤
        ENNReal.ofReal (C * (L : ℝ) ^ ((m : ℝ) / 2)) *
          (∑ α ∈ S j,
            ENNReal.ofReal (((L : ℝ) ^ (m + 1))⁻¹) *
              eLpNorm (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure E (intPoint (L : ℝ) k) (L : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      intro j
      have hcoe : ((∑ α ∈ S j, g j α : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
          ∑ α ∈ S j, (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
        ext x; simp [Finset.sum_apply]
      rw [hcoe]
      have hcs := ENNReal.rpow_le_rpow
        (eLpNorm_finset_sum_le_cs_measure
          (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ))
          (S j) (fun α ↦ (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) one_le_two) zero_le_two
      rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) zero_le_two, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one] at hcs
      have hcard : ((S j).card : ℝ) ≤ (L : ℝ) ^ m := by
        dsimp only [L]; rw [Nat.cast_mul]
        simpa [Fintype.card_fun, Fintype.card_fin] using
          (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_univ (S j))
      have hsq : ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
            eLpNorm (∑ α ∈ S j, (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) (ENNReal.ofReal 2)
              (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ)) ^ (2 : ℝ) ≤
          ENNReal.ofReal (C_sq * (L : ℝ) ^ m) *
            ∑ α ∈ S j, ENNReal.ofReal (((L : ℝ) ^ (m + 1))⁻¹) *
              eLpNorm (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure E (intPoint (L : ℝ) k) (L : ℝ)) ^ (2 : ℝ) := by
        refine (mul_le_mul_right hcs _).trans ?_
        rw [mul_left_comm, Finset.mul_sum]
        have hsum : ∑ α ∈ S j, ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
              eLpNorm (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ)) ^ (2 : ℝ) ≤
            ENNReal.ofReal C_sq *
              ∑ α ∈ S j, ENNReal.ofReal (((L : ℝ) ^ (m + 1))⁻¹) *
                eLpNorm (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                  (prodWeightMeasure E (intPoint (L : ℝ) k) (L : ℝ)) ^ (2 : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum fun α hα ↦ hsingle k d j α hα
        refine (mul_le_mul_right hsum _).trans ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm ((S j).card : ℝ)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left hcard hC_sq_pos.le)) _
      refine (ENNReal.rpow_le_rpow hsq (by norm_num)).trans_eq ?_
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
        Real.mul_rpow hC_sq_pos.le (pow_nonneg hL_pos.le _),
        ← Real.rpow_natCast (L : ℝ) m, ← Real.rpow_mul hL_pos.le, mul_one_div]
    simp only [Finset.sum_singleton, div_self (two_ne_zero (α := ℝ)), ENNReal.rpow_one]
    refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac j) (by positivity)).trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((m + 1 : ℕ) : ℝ) * (p / ((m : ℝ) + 1)) = p by
        push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity],
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le]
  have hpow : parabLatticeAvg p (E + 2) (K : ℝ) 2 (fun j ↦ {τ j})
        (fun j _ ↦ ∑ θ ∈ S j, g j θ) ^ p ≤
      ENNReal.ofReal ((C * (L : ℝ) ^ ((m : ℝ) / 2)) ^ p) *
        parabLatticeAvg p E (L : ℝ) 2 S g ^ p := by
    rw [parabLatticeAvg_rpow hp0, parabLatticeAvg_rpow hp0, ← e_div.tsum_eq, tsum_prod']
    have htsum : ∑' k : Fin (m + 1) → ℤ, ∑' d : Fin (m + 1) → Fin q_nat,
          (∏ j : Fin (m + 1),
            (∑ θ ∈ ({τ j} : Finset (ParabGridIdx m K)),
              (ENNReal.ofReal (((K : ℝ) ^ (m + 1))⁻¹) *
                eLpNorm ((∑ α ∈ S j, g j α : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
                  EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                  (prodWeightMeasure (E + 2) (intPoint (K : ℝ) (e_div (k, d))) (K : ℝ)) ^
                    (2 : ℝ)) ^ (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal ((q_nat : ℝ) ^ (m + 1)) *
          (ENNReal.ofReal ((C * (L : ℝ) ^ ((m : ℝ) / 2)) ^ p) *
            ∑' k : Fin (m + 1) → ℤ,
              (∏ j : Fin (m + 1),
                (∑ α ∈ S j,
                  (ENNReal.ofReal (((L : ℝ) ^ (m + 1))⁻¹) *
                    eLpNorm (g j α : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal 2)
                      (prodWeightMeasure E (intPoint (L : ℝ) k) (L : ℝ)) ^ (2 : ℝ)) ^
                    (2 / (2 : ℝ))) ^ (1 / 2 : ℝ)) ^ (p / ((m : ℝ) + 1))) := by
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun k ↦ ?_
      rw [tsum_fintype]
      refine (Finset.sum_le_sum fun d _ ↦ hterm k d).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    refine (mul_le_mul_right htsum _).trans_eq ?_
    have hKL_mul : (K : ℝ) ^ (m + 1) * (q_nat : ℝ) ^ (m + 1) = (L : ℝ) ^ (m + 1) := by
      rw [← mul_pow]; exact_mod_cast rfl
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hKL_mul, mul_left_comm]
  have hfin := ENNReal.rpow_le_rpow hpow (one_div_nonneg.mpr hp0.le)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp0.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp0.le),
    ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at hfin
  exact hfin

private lemma delta0_lt_alpha {m : ℕ} (hm : 1 ≤ m) {α₀ α : ℝ} (hα₀ : 0 < α₀) (hα : α₀ ≤ α) :
    (2 : ℝ)⁻¹ ^ (⌈((m : ℝ) + 2) / α₀⌉₊ + 1) < α := by
  set s : ℕ := ⌈((m : ℝ) + 2) / α₀⌉₊
  have hpow_gt : ((s + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (s + 1) := by
    exact_mod_cast Nat.lt_two_pow_self (n := s + 1)
  have hinv_lt : (2 : ℝ)⁻¹ ^ (s + 1) < (((s + 1 : ℕ) : ℝ))⁻¹ := by
    rw [inv_pow]; exact inv_strictAnti₀ (by positivity) hpow_gt
  have hs1_gt : α₀⁻¹ < ((s + 1 : ℕ) : ℝ) := by
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h1 : α₀⁻¹ ≤ ((m : ℝ) + 2) / α₀ := by
      rw [inv_eq_one_div]; exact div_le_div_of_nonneg_right (by linarith) hα₀.le
    have hs_ge : ((m : ℝ) + 2) / α₀ ≤ (s : ℝ) := Nat.le_ceil _
    push_cast; linarith
  exact (hinv_lt.trans (by
    rw [← inv_inv α₀]; exact inv_strictAnti₀ (inv_pos.mpr hα₀) hs1_gt)).trans_le hα

private lemma small_b_r_le {s j₀ r : ℕ} (hbj : (j₀ + r) / 2 ^ s < j₀) :
    r ≤ 2 ^ s * (j₀ + 1) := by
  have ha_eq : 2 ^ s * ((j₀ + r) / 2 ^ s) + (j₀ + r) % 2 ^ s = j₀ + r :=
    Nat.div_add_mod (j₀ + r) (2 ^ s)
  have hrem_lt : (j₀ + r) % 2 ^ s < 2 ^ s := Nat.mod_lt (j₀ + r) (pow_pos zero_lt_two s)
  have : 2 ^ s * ((j₀ + r) / 2 ^ s) + (j₀ + r) % 2 ^ s < 2 ^ s * (j₀ + 1) := by
    calc 2 ^ s * ((j₀ + r) / 2 ^ s) + (j₀ + r) % 2 ^ s
        < 2 ^ s * ((j₀ + r) / 2 ^ s) + 2 ^ s := Nat.add_lt_add_left hrem_lt _
      _ = 2 ^ s * ((j₀ + r) / 2 ^ s + 1) := by ring
      _ ≤ 2 ^ s * j₀ := Nat.mul_le_mul_left _ hbj
      _ ≤ 2 ^ s * (j₀ + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  omega

private lemma parab_multilinear_large_scale_avg {m : ℕ} (hm : 1 ≤ m)
    {p α₀ α C₀ ν : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (hC₀ : 0 < C₀) (hν : 0 < ν)
    (hdec : ∀ k : ℕ, StdParabDecoupling m p 2 (2 ^ k) (C₀ * ((2 ^ k : ℕ) : ℝ) ^ α))
    (j₀ : ℕ) (τ : Fin (m + 1) → ParabGridIdx m (2 ^ j₀))
    (htrans : ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
      (∀ j i, |c j i - parabGridCenter m (2 ^ j₀) (τ j) i| ≤ ((2 ^ j₀ : ℕ) : ℝ)⁻¹) →
      ν ≤ |(paraboloidNormalMatrix c).det|) :
    let s : ℕ := ⌈((m : ℝ) + 2) / α₀⌉₊
    let δ₀ : ℝ := (2 : ℝ)⁻¹ ^ (s + 1)
    let E_s : ℝ := 2 + 4 * ((m : ℝ) + 2) * (s : ℝ)
    ∃ C_core : ℝ, 0 < C_core ∧ ∀ (r : ℕ) (hbj : j₀ ≤ (j₀ + r) / 2 ^ s)
      (f : Fin (m + 1) → ParabGridIdx m (2 ^ r) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)),
      (∀ j θ, Function.support ((𝓕 (f j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
        parabGridCap m (2 ^ j₀ * 2 ^ r) 2 (parabRefineIdx (τ j) θ)) →
      let b : ℕ := (j₀ + r) / 2 ^ s
      ∃ g₀ : Fin (m + 1) → ParabGridIdx m (2 ^ b) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ j, ∀ γ ∈ subcapSet j₀ b hbj (τ j), Function.support
          ((𝓕 (g₀ j γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ b) 2 γ) ∧
        (∀ j, ∑ θ : ParabGridIdx m (2 ^ r), f j θ = ∑ γ ∈ subcapSet j₀ b hbj (τ j), g₀ j γ) ∧
        ENNReal.ofReal (((2 ^ b : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
          parabLatticeAvg p E_s ((2 ^ b : ℕ) : ℝ) 2 (fun j ↦ subcapSet j₀ b hbj (τ j)) g₀ ≤
        ENNReal.ofReal (C_core * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) *
          (∏ j : Fin (m + 1), (∑ θ : ParabGridIdx m (2 ^ r),
            eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) := by
  intro s δ₀ E_s
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  have hα_pos : 0 < α := lt_of_lt_of_le hα₀ hα
  have hs_ge : ((m : ℝ) + 2) / α₀ ≤ (s : ℝ) := Nat.le_ceil _
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_lt : δ₀ < α := delta0_lt_alpha hm hα₀ hα
  obtain ⟨C_iter, hC_iter_pos, hiter⟩ :=
    parab_iter_step_multilinear hm hp2 hp_hi hα_pos hC₀ hν hδ₀_pos hdec s s le_rfl
  let C_core : ℝ := C_iter * ((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2) *
    ((2 ^ j₀ : ℕ) : ℝ) ^ (α - δ₀)
  refine ⟨C_core, by dsimp only [C_core]; positivity, ?_⟩
  intro r hbj f hsupp b
  let a : ℕ := j₀ + r
  have ha_eq : 2 ^ s * b + a % 2 ^ s = a := Nat.div_add_mod a (2 ^ s)
  have hrem_lt : a % 2 ^ s < 2 ^ s := Nat.mod_lt a (pow_pos zero_lt_two s)
  have hjs : j₀ ≤ 2 ^ s * b := hbj.trans (Nat.le_mul_of_pos_left b (pow_pos zero_lt_two s))
  have hsa : 2 ^ s * b ≤ a := by omega
  have hja : j₀ ≤ a := Nat.le_add_right j₀ r
  have hmul_a : 2 ^ j₀ * 2 ^ r = 2 ^ a := (pow_add 2 j₀ r).symm
  have hr_eq : a - j₀ = r := by omega
  let f_a : Fin (m + 1) → ParabGridIdx m (2 ^ a) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun j γ ↦ if hγ : γ ∈ subcapSet j₀ a hja (τ j) then
      f j (parabCastIdx (by simp) ((parabRefineEquiv m (2 ^ j₀) (2 ^ r)
        (pow_pos zero_lt_two r)).symm (parabCastIdx hmul_a.symm γ)).2)
    else 0
  have hf_a_val : ∀ (j : Fin (m + 1)) (θ : ParabGridIdx m (2 ^ r)),
      f_a j (parabCastIdx hmul_a (parabRefineIdx (τ j) θ)) = f j θ := fun j θ ↦ by
    have hmem : parabCastIdx hmul_a (parabRefineIdx (τ j) θ) ∈ subcapSet j₀ a hja (τ j) := by
      refine Finset.mem_image.mpr ⟨parabCastIdx (by simp [hr_eq]) θ, Finset.mem_univ _, ?_⟩
      funext i; apply Fin.ext; simp [parabCastIdx_val, parabRefineIdx_val, hr_eq]
    simp only [f_a, hmem, ↓reduceDIte]
    congr 1
    have hcast : parabCastIdx hmul_a.symm (parabCastIdx hmul_a (parabRefineIdx (τ j) θ)) =
        parabRefineIdx (τ j) θ := by funext i; apply Fin.ext; rfl
    rw [hcast]
    have hsymm := (parabRefineEquiv m (2 ^ j₀) (2 ^ r) (pow_pos zero_lt_two r)).symm_apply_apply
      (τ j, θ)
    rw [parabRefineEquiv_apply] at hsymm
    rw [hsymm]; funext i; apply Fin.ext; rfl
  have hf_a_supp : ∀ j, ∀ γ ∈ subcapSet j₀ a hja (τ j), Function.support
      ((𝓕 (f_a j γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ a) 2 γ := by
    intro j γ hγ
    rcases Finset.mem_image.mp hγ with ⟨β, _, rfl⟩
    let θ : ParabGridIdx m (2 ^ r) := parabCastIdx (by simp [hr_eq]) β
    have hγ_eq : parabCastIdx (pow_two_split hja) (parabRefineIdx (τ j) β) =
        parabCastIdx hmul_a (parabRefineIdx (τ j) θ) := by
      funext i; apply Fin.ext; simp [θ, parabCastIdx_val, parabRefineIdx_val, hr_eq]
    rw [hγ_eq, hf_a_val j θ, parabGridCap_castIdx]
    exact hsupp j θ
  let g_s : Fin (m + 1) → ParabGridIdx m (2 ^ (2 ^ s * b)) →
      𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun j ↦ groupCaps hsa (f_a j)
  have hgs_supp : ∀ j, ∀ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j), Function.support
      ((𝓕 (g_s j γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
        EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ (2 ^ s * b)) 2 γ :=
    fun j ↦ groupCaps_supp hjs hsa (τ j) (f_a j) (hf_a_supp j)
  have hb_eq : 2 ^ (s - s) * b = b := by simp
  have hpow_b_eq : 2 ^ (2 ^ (s - s) * b) = 2 ^ b := by rw [hb_eq]
  have h0s : 2 ^ (s - s) * b ≤ 2 ^ s * b := by
    simp [Nat.le_mul_of_pos_left b (pow_pos zero_lt_two s)]
  have hj0 : j₀ ≤ 2 ^ (s - s) * b := by simpa using hbj
  let g_0_raw := fun j ↦ groupCaps h0s (g_s j)
  let g₀ : Fin (m + 1) → ParabGridIdx m (2 ^ b) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
    fun j γ ↦ g_0_raw j (parabCastIdx hpow_b_eq.symm γ)
  have hS_img : ∀ j, (subcapSet j₀ (2 ^ (s - s) * b) hj0 (τ j)).image (parabCastIdx hpow_b_eq) =
      subcapSet j₀ b hbj (τ j) := fun j ↦ by
    ext γ; simp only [subcapSet, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, ⟨β, rfl⟩, rfl⟩
      refine ⟨parabCastIdx (by rw [hb_eq]) β, ?_⟩
      funext i; apply Fin.ext; simp [parabCastIdx_val, parabRefineIdx_val]
    · rintro ⟨β, rfl⟩
      refine ⟨_, ⟨parabCastIdx (by rw [hb_eq]) β, rfl⟩, ?_⟩
      funext i; apply Fin.ext; simp [parabCastIdx_val, parabRefineIdx_val]
  refine ⟨g₀, ?_, ?_, ?_⟩
  · intro j γ hγ
    have hmem : parabCastIdx hpow_b_eq.symm γ ∈ subcapSet j₀ (2 ^ (s - s) * b) hj0 (τ j) := by
      rw [← hS_img j] at hγ
      rcases Finset.mem_image.mp hγ with ⟨γ', hγ', rfl⟩
      convert hγ' using 1; funext i; apply Fin.ext; rfl
    have hc := groupCaps_supp hj0 h0s (τ j) (g_s j) (hgs_supp j) _ hmem
    rwa [parabGridCap_castIdx] at hc
  · intro j
    rw [← hS_img j, Finset.sum_image (fun _ _ _ _ h ↦ parabCastIdx_injective hpow_b_eq h)]
    have hcast_id : ∀ α : ParabGridIdx m (2 ^ (2 ^ (s - s) * b)),
        g₀ j (parabCastIdx hpow_b_eq α) = g_0_raw j α := fun α ↦ by
      dsimp only [g₀]; congr 1
    simp_rw [hcast_id]
    dsimp only [g_0_raw, g_s, groupCaps]
    rw [sum_subcapSet_group hj0 h0s (τ j) (F := fun α ↦ ∑ δ : ParabGridIdx m (2 ^ (a - 2 ^ s * b)),
        f_a j (parabCastIdx (pow_two_split hsa) (parabRefineIdx α δ))),
      sum_subcapSet_group hjs hsa (τ j) (F := f_a j),
      sum_subcapSet_eq_univ_refine rfl hja (τ j) (F := f_a j)]
    exact (Finset.sum_congr rfl fun θ _ ↦ hf_a_val j θ).symm
  · have havg_eq : parabLatticeAvg p E_s ((2 ^ b : ℕ) : ℝ) 2 (fun j ↦ subcapSet j₀ b hbj (τ j)) g₀ =
        parabLatticeAvg p E_s ((2 ^ (2 ^ (s - s) * b) : ℕ) : ℝ) 2
          (fun j ↦ subcapSet j₀ (2 ^ (s - s) * b) hj0 (τ j)) g_0_raw := by
      have hre := parabLatticeAvg_recast hpow_b_eq p E_s ((2 ^ b : ℕ) : ℝ) 2
        (fun j ↦ subcapSet j₀ (2 ^ (s - s) * b) hj0 (τ j)) g₀
      have harg : (fun j α ↦ g₀ j (parabCastIdx hpow_b_eq α)) = g_0_raw := by
        funext j α; dsimp only [g₀]; congr 1
      rw [harg] at hre
      simp only [hS_img] at hre
      rw [← hre]
      congr 1; exact_mod_cast hpow_b_eq.symm
    rw [havg_eq]
    have hgs_norm : ∀ j,
        (∑ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j),
          eLpNorm (g_s j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
            (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal (((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
          (∑ θ : ParabGridIdx m (2 ^ r),
            eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun j ↦ by
      have hrem_dec := groupCaps_decouple hjs hsa hp0
        (stdParabDecoupling_trivial (m := m) (N := 2 ^ (a - 2 ^ s * b)) hp1 2) (τ j) (f_a j)
        (hf_a_supp j)
      have hcard_le : ((2 ^ (a - 2 ^ s * b) : ℕ) : ℝ) ^ ((m : ℝ) / 2) ≤
          ((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two (by omega : a - 2 ^ s * b ≤ 2 ^ s))
          (by positivity)
      refine hrem_dec.trans (mul_le_mul' (ENNReal.ofReal_le_ofReal hcard_le) (le_of_eq ?_))
      congr 1
      rw [sum_subcapSet_eq_univ_refine rfl hja (τ j)]
      exact Finset.sum_congr rfl fun θ _ ↦ by rw [hf_a_val j θ]
    have hG_le : (∏ j : Fin (m + 1),
          (∑ γ ∈ subcapSet j₀ (2 ^ s * b) hjs (τ j),
            eLpNorm (g_s j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal (((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
          (∏ j : Fin (m + 1),
            (∑ θ : ParabGridIdx m (2 ^ r),
              eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) := by
      refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hgs_norm j)
        (by positivity)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity], ENNReal.rpow_one]
    have hiter_app := hiter j₀ b hbj τ htrans g_s hgs_supp
    refine ((mul_le_mul_right hiter_app _).trans
      (mul_le_mul_right (mul_le_mul_right hG_le _) _)).trans ?_
    simp only [Nat.sub_self, pow_zero]
    have hrew : ∀ x y z w : ℝ≥0∞, x * (y * (z * w)) = (x * y * z) * w := fun _ _ _ _ ↦ by ring
    rw [hrew]
    refine mul_le_mul_left ?_ _
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hNb_pos : (0 : ℝ) < ((2 ^ b : ℕ) : ℝ) := by positivity
    have hNb_ge1 : (1 : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_two_pow
    have hexp_le : (m : ℝ) / 2 + (δ₀ * ((2 ^ s : ℝ) - 1) +
        α * ((2 ^ s : ℝ) - (1 + (s : ℝ) / 2) * 1)) ≤ (2 ^ s : ℝ) * (α - δ₀) := by
      have h2s_δ : (2 ^ s : ℝ) * δ₀ = 1 / 2 := by
        dsimp only [δ₀]; rw [inv_pow, pow_succ]; field_simp [show (2 : ℝ) ^ s ≠ 0 by positivity]
      have hsα : (m : ℝ) + 2 ≤ α * (s : ℝ) := by
        have h1 : (m : ℝ) + 2 ≤ (s : ℝ) * α₀ := (div_le_iff₀ hα₀).mp hs_ge
        nlinarith [Nat.cast_nonneg (α := ℝ) s]
      nlinarith
    have hNb_bound : ((2 ^ b : ℕ) : ℝ) ^ ((m : ℝ) / 2) *
        ((2 ^ b : ℕ) : ℝ) ^ (δ₀ * ((2 ^ s : ℝ) - 1) +
          α * ((2 ^ s : ℝ) - (1 + (s : ℝ) / 2) * 1)) ≤
        ((2 ^ j₀ : ℕ) : ℝ) ^ (α - δ₀) * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) := by
      rw [← Real.rpow_add hNb_pos]
      calc ((2 ^ b : ℕ) : ℝ) ^ ((m : ℝ) / 2 + (δ₀ * ((2 ^ s : ℝ) - 1) +
              α * ((2 ^ s : ℝ) - (1 + (s : ℝ) / 2) * 1)))
          ≤ ((2 ^ b : ℕ) : ℝ) ^ ((2 ^ s : ℝ) * (α - δ₀)) :=
            Real.rpow_le_rpow_of_exponent_le hNb_ge1 hexp_le
        _ = ((2 ^ (2 ^ s * b) : ℕ) : ℝ) ^ (α - δ₀) := by
            rw [Real.rpow_mul hNb_pos.le,
              show (2 : ℝ) ^ s = ((2 ^ s : ℕ) : ℝ) by push_cast; rfl,
              Real.rpow_natCast, ← Nat.cast_pow, ← pow_mul, mul_comm b (2 ^ s)]
        _ ≤ ((2 ^ a : ℕ) : ℝ) ^ (α - δ₀) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _)
              (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two hsa) (sub_nonneg.mpr hδ₀_lt.le)
        _ = ((2 ^ j₀ : ℕ) : ℝ) ^ (α - δ₀) * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) := by
            rw [← hmul_a, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    calc ((2 ^ b : ℕ) : ℝ) ^ ((m : ℝ) / 2) *
          (C_iter * ((2 ^ b : ℕ) : ℝ) ^ (δ₀ * ((2 ^ s : ℝ) - 1) +
            α * ((2 ^ s : ℝ) - (1 + (s : ℝ) / 2) * 1))) *
          ((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2)
        = (C_iter * ((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
            (((2 ^ b : ℕ) : ℝ) ^ ((m : ℝ) / 2) *
              ((2 ^ b : ℕ) : ℝ) ^ (δ₀ * ((2 ^ s : ℝ) - 1) +
                α * ((2 ^ s : ℝ) - (1 + (s : ℝ) / 2) * 1))) := by ring
      _ ≤ (C_iter * ((2 ^ (2 ^ s) : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
            (((2 ^ j₀ : ℕ) : ℝ) ^ (α - δ₀) * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) :=
          mul_le_mul_of_nonneg_left hNb_bound (by positivity)
      _ = C_core * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) := by dsimp only [C_core]; ring

/-- **Multilinear Paraboloid Decoupling Improvement**:
For $m \ge 1$, $2 \le p \le 2(m + 2) / m$, $\alpha \ge \alpha_0 > 0$, $C_0 > 0$, and $\nu > 0$,
assuming uniform $\nu$-transversality across $m + 1$ coarse caps $\tau_j$ at scale $2^{j_0}$ and
the dyadic decoupling bound `StdParabDecoupling m p 2 (2 ^ k) (C₀ * (2 ^ k) ^ α)` for all $k$,
multilinear $L^p$ decoupling at every dyadic refinement scale $2^{j_0} \cdot 2^r$ holds with
exponent strictly improved by
$\delta_0(m, \alpha_0) = 2^{-(\lceil (m + 2) / \alpha_0 \rceil + 1)}$. -/
theorem multilinear_parab_decoupling_of_std {m : ℕ} (hm : 1 ≤ m)
    {p α₀ α C₀ ν : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (hC₀ : 0 < C₀) (hν : 0 < ν)
    (hdec : ∀ k : ℕ, StdParabDecoupling m p 2 (2 ^ k) (C₀ * ((2 ^ k : ℕ) : ℝ) ^ α))
    (j₀ : ℕ) (τ : Fin (m + 1) → ParabGridIdx m (2 ^ j₀))
    (htrans : ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
      (∀ j i, |c j i - parabGridCenter m (2 ^ j₀) (τ j) i| ≤ ((2 ^ j₀ : ℕ) : ℝ)⁻¹) →
      ν ≤ |(paraboloidNormalMatrix c).det|) :
    let δ₀ : ℝ := (2 : ℝ)⁻¹ ^ (⌈((m : ℝ) + 2) / α₀⌉₊ + 1)
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      ∀ f : Fin (m + 1) → ParabGridIdx m (2 ^ r) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ j θ, Function.support
          ((𝓕 (f j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
          parabGridCap m (2 ^ j₀ * 2 ^ r) 2 (parabRefineIdx (τ j) θ)) →
        (∫⁻ x, (∏ j : Fin (m + 1),
            ‖(∑ θ : ParabGridIdx m (2 ^ r), (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ) ^
              (p / ((m : ℝ) + 1))) ^ (1 / p) ≤
          ENNReal.ofReal (C * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) *
            (∏ j : Fin (m + 1),
              (∑ θ : ParabGridIdx m (2 ^ r),
                eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
              (1 / ((m : ℝ) + 1)) := by
  intro δ₀
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let s : ℕ := ⌈((m : ℝ) + 2) / α₀⌉₊
  let E_s : ℝ := 2 + 4 * ((m : ℝ) + 2) * (s : ℝ)
  have hδ₀_lt : δ₀ < α := delta0_lt_alpha hm hα₀ hα
  obtain ⟨C_init, hC_init_pos, hinit⟩ := parabLatticeAvg_init (m := m) (p := p) (E := E_s) hp2
    (by dsimp only [E_s]; positivity)
  obtain ⟨C_core, hC_core_pos, hcore⟩ :=
    parab_multilinear_large_scale_avg hm hp2 hp_hi hα₀ hα hC₀ hν hdec j₀ τ htrans
  let C_small : ℝ := ((2 ^ (2 ^ s * (j₀ + 1)) : ℕ) : ℝ) ^ ((m : ℝ) / 2)
  let C_large : ℝ := C_init * C_core
  refine ⟨max C_small C_large,
    lt_of_lt_of_le (by dsimp only [C_small]; positivity) (le_max_left _ _),
    fun r f hsupp ↦ ?_⟩
  let a : ℕ := j₀ + r
  let b : ℕ := a / 2 ^ s
  by_cases hbj : b < j₀
  · have hr_le : r ≤ 2 ^ s * (j₀ + 1) := small_b_r_le hbj
    have hhol := lintegral_prod_rpow_le_prod_lintegral volume
      (fun j x ↦ ‖(∑ θ : ParabGridIdx m (2 ^ r),
        (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p)
      (fun j ↦ (((by
        convert continuous_finsetSum Finset.univ fun θ _ ↦ (f j θ).continuous using 1
        ext x; simp : Continuous (∑ θ : ParabGridIdx m (2 ^ r),
          (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))).eNorm.measurable.pow_const
          p).aemeasurable))
    have hLHS : ∀ x, (∏ j : Fin (m + 1),
          ‖(∑ θ : ParabGridIdx m (2 ^ r), (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ) ^
            (p / ((m : ℝ) + 1)) =
        (∏ j : Fin (m + 1),
          ‖(∑ θ : ParabGridIdx m (2 ^ r), (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p) ^
            (1 / ((m + 1 : ℕ) : ℝ)) := fun x ↦ by
      rw [← ennreal_rpow_finset_prod _ _ hp0.le, ← ENNReal.rpow_mul, Nat.cast_add, Nat.cast_one,
        mul_one_div]
    simp_rw [hLHS]
    have hfac : ∀ j, ∫⁻ x, ‖(∑ θ : ParabGridIdx m (2 ^ r),
            (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p ≤
        (ENNReal.ofReal (((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
          (∑ θ : ParabGridIdx m (2 ^ r),
            eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
              (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ p := fun j ↦ by
      have hcs := eLpNorm_finset_sum_le_cs Finset.univ
        (fun θ : ParabGridIdx m (2 ^ r) ↦ (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) hp1
      have hcont : Continuous (∑ θ : ParabGridIdx m (2 ^ r),
          (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) := by
        convert continuous_finsetSum Finset.univ fun θ _ ↦ (f j θ).continuous using 1; ext x; simp
      have hl : ∫⁻ x, ‖(∑ θ : ParabGridIdx m (2 ^ r),
            (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) x‖ₑ ^ p =
          eLpNorm (∑ θ : ParabGridIdx m (2 ^ r),
            (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) (ENNReal.ofReal p) volume ^ p := by
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
          ENNReal.ofReal_ne_top hcont.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le,
          one_div, ← ENNReal.rpow_mul, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
      rw [hl]
      refine ENNReal.rpow_le_rpow (hcs.trans_eq ?_) hp0.le
      congr 2
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
        ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
    have hstep := (ENNReal.rpow_le_rpow (hhol.trans (ENNReal.rpow_le_rpow
      (Finset.prod_le_prod fun j _ ↦ hfac j) (by positivity))) (one_div_nonneg.mpr hp0.le))
    rw [← ennreal_rpow_finset_prod _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      show ((m + 1 : ℕ) : ℝ) * (p * (1 / ((m + 1 : ℕ) : ℝ) * (1 / p))) = 1 by
        field_simp [hp0.ne', show ((m + 1 : ℕ) : ℝ) ≠ 0 by positivity], ENNReal.rpow_one,
      show p * (1 / ((m + 1 : ℕ) : ℝ) * (1 / p)) = 1 / ((m : ℝ) + 1) by
        push_cast; field_simp [hp0.ne', show (m : ℝ) + 1 ≠ 0 by positivity]] at hstep
    refine hstep.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
    have h1 : ((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2) ≤ C_small :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two hr_le) (by positivity)
    have h2 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_two_pow) (sub_nonneg.mpr hδ₀_lt.le)
    calc ((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2) ≤ C_small * 1 := by linarith
      _ ≤ max C_small C_large * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) :=
          mul_le_mul (le_max_left _ _) h2 zero_le_one
            (le_trans (by dsimp only [C_small]; positivity) (le_max_left _ _))
  · push Not at hbj
    obtain ⟨g₀, hg₀_supp, hg₀_sum, hg₀_bound⟩ := hcore r hbj f hsupp
    have hsum_coe : ∀ j,
        (∑ θ : ParabGridIdx m (2 ^ r), (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)) =
        ∑ γ ∈ subcapSet j₀ b hbj (τ j), (g₀ j γ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := fun j ↦ by
      ext x
      have hx := congrArg (fun φ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) ↦ φ x) (hg₀_sum j)
      simpa [Finset.sum_apply] using hx
    simp_rw [hsum_coe]
    have hinit_app := hinit (N := 2 ^ b) Nat.one_le_two_pow
      (fun j ↦ subcapSet j₀ b hbj (τ j)) g₀ hg₀_supp
    rw [ENNReal.ofReal_mul hC_init_pos.le, mul_assoc] at hinit_app
    refine (hinit_app.trans (mul_le_mul_right hg₀_bound _)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC_init_pos.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : C_init * (C_core * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) =
        C_large * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) := by dsimp only [C_large]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- **Lattice-Average Multilinear Paraboloid Decoupling Improvement**:
For $m \ge 1$, $2 \le p \le 2(m + 2) / m$, $\alpha \ge \alpha_0 > 0$, $C_0 > 0$, and $\nu > 0$,
under the same uniform $\nu$-transversality and dyadic decoupling hypotheses as
`multilinear_parab_decoupling_of_std`, bounds the scale-$2^{j_0}$ weighted $L^2$ lattice average
`parabLatticeAvg p E₀ (2 ^ j₀) 2` with $E_0 = 4 + 4(m + 2)\lceil (m + 2) / \alpha_0 \rceil$ and
exponent improvement $\delta_0(m, \alpha_0) = 2^{-(\lceil (m + 2) / \alpha_0 \rceil + 1)}$. -/
theorem multilinear_parab_decoupling_latticeAvg {m : ℕ} (hm : 1 ≤ m)
    {p α₀ α C₀ ν : ℝ} (hp2 : 2 ≤ p) (hp_hi : p ≤ 2 * ((m : ℝ) + 2) / (m : ℝ))
    (hα₀ : 0 < α₀) (hα : α₀ ≤ α) (hC₀ : 0 < C₀) (hν : 0 < ν)
    (hdec : ∀ k : ℕ, StdParabDecoupling m p 2 (2 ^ k) (C₀ * ((2 ^ k : ℕ) : ℝ) ^ α))
    (j₀ : ℕ) (τ : Fin (m + 1) → ParabGridIdx m (2 ^ j₀))
    (htrans : ∀ c : Fin (m + 1) → EuclideanSpace ℝ (Fin m),
      (∀ j i, |c j i - parabGridCenter m (2 ^ j₀) (τ j) i| ≤ ((2 ^ j₀ : ℕ) : ℝ)⁻¹) →
      ν ≤ |(paraboloidNormalMatrix c).det|) :
    let δ₀ : ℝ := (2 : ℝ)⁻¹ ^ (⌈((m : ℝ) + 2) / α₀⌉₊ + 1)
    let E₀ : ℝ := 4 + 4 * ((m : ℝ) + 2) * (⌈((m : ℝ) + 2) / α₀⌉₊ : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℕ,
      ∀ f : Fin (m + 1) → ParabGridIdx m (2 ^ r) → 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ),
        (∀ j θ, Function.support
          ((𝓕 (f j θ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
            EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆
          parabGridCap m (2 ^ j₀ * 2 ^ r) 2 (parabRefineIdx (τ j) θ)) →
        parabLatticeAvg p E₀ ((2 ^ j₀ : ℕ) : ℝ) 2 (fun j ↦ {τ j})
            (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), f j θ) ≤
          ENNReal.ofReal (C * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) *
            (∏ j : Fin (m + 1),
              (∑ θ : ParabGridIdx m (2 ^ r),
                eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                  (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^
              (1 / ((m : ℝ) + 1)) := by
  intro δ₀ E₀
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ p := by linarith
  let s : ℕ := ⌈((m : ℝ) + 2) / α₀⌉₊
  let E_s : ℝ := 2 + 4 * ((m : ℝ) + 2) * (s : ℝ)
  have hE₀_eq : E₀ = E_s + 2 := by dsimp only [E₀, E_s, s]; ring
  have hE₀_ge2 : 2 ≤ E₀ := by
    dsimp only [E₀]
    linarith [show (0 : ℝ) ≤ 4 * ((m : ℝ) + 2) * (⌈((m : ℝ) + 2) / α₀⌉₊ : ℝ) by positivity]
  have hδ₀_lt : δ₀ < α := delta0_lt_alpha hm hα₀ hα
  obtain ⟨C_init, hC_init_pos, hinit⟩ := parabLatticeAvg_init_from_coarse
    (m := m) (p := p) (E := E_s) hp2 (by dsimp only [E_s]; positivity)
  obtain ⟨C_core, hC_core_pos, hcore⟩ :=
    parab_multilinear_large_scale_avg hm hp2 hp_hi hα₀ hα hC₀ hν hdec j₀ τ htrans
  let C_triv : ℝ := (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) * (1 / 2 - 1 / p)) *
    (4 : ℝ) ^ (((m + 1 : ℕ) : ℝ) / p)
  let C_small : ℝ := C_triv * ((2 ^ (2 ^ s * (j₀ + 1)) : ℕ) : ℝ) ^ ((m : ℝ) / 2)
  let C_large : ℝ := C_init * C_core
  refine ⟨max C_small C_large,
    lt_of_lt_of_le (by dsimp only [C_small, C_triv]; positivity) (le_max_left _ _),
    fun r f hsupp ↦ ?_⟩
  let a : ℕ := j₀ + r
  let b : ℕ := a / 2 ^ s
  by_cases hbj : b < j₀
  · have hr_le : r ≤ 2 ^ s * (j₀ + 1) := small_b_r_le hbj
    have hK_pos : (0 : ℝ) < ((2 ^ j₀ : ℕ) : ℝ) := by positivity
    have h1 := parabLatticeAvg_l2_to_lq (m := m) (E := E₀) hp0 hE₀_ge2 hK_pos hp2
      (fun j ↦ {τ j}) (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), f j θ)
    have h2 := parabLatticeAvg_lp_to_global (m := m) (E := E₀) hp2 hE₀_ge2 hK_pos
      (fun j ↦ {τ j}) (fun j _ ↦ ∑ θ : ParabGridIdx m (2 ^ r), f j θ)
    have h3 : (∏ j : Fin (m + 1),
          (∑ _ ∈ ({τ j} : Finset (ParabGridIdx m (2 ^ j₀))),
            eLpNorm ((∑ θ : ParabGridIdx m (2 ^ r), f j θ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
            (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) ≤
        ENNReal.ofReal (((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
          (∏ j : Fin (m + 1),
            (∑ θ : ParabGridIdx m (2 ^ r),
              eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) ^ (1 / ((m : ℝ) + 1)) := by
      have hfac : ∀ j, (∑ _ ∈ ({τ j} : Finset (ParabGridIdx m (2 ^ j₀))),
            eLpNorm ((∑ θ : ParabGridIdx m (2 ^ r), f j θ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^
            (1 / 2 : ℝ) ≤
          ENNReal.ofReal (((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2)) *
            (∑ θ : ParabGridIdx m (2 ^ r),
              eLpNorm (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ)
                (ENNReal.ofReal p) volume ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun j ↦ by
        rw [Finset.sum_singleton, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
          ENNReal.rpow_one]
        have hcoe : ((∑ θ : ParabGridIdx m (2 ^ r), f j θ : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
              EuclideanSpace ℝ (Fin (m + 1)) → ℂ) =
            ∑ θ : ParabGridIdx m (2 ^ r), (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ) := by
          ext x; simp [Finset.sum_apply]
        rw [hcoe]
        refine (eLpNorm_finset_sum_le_cs Finset.univ
          (fun θ : ParabGridIdx m (2 ^ r) ↦ (f j θ : EuclideanSpace ℝ (Fin (m + 1)) → ℂ))
          hp1).trans_eq ?_
        congr 2
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow,
          ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
      refine (ENNReal.rpow_le_rpow (Finset.prod_le_prod fun j _ ↦ hfac j)
        (by positivity)).trans_eq ?_
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
        show ((m + 1 : ℕ) : ℝ) * (1 / ((m : ℝ) + 1)) = 1 by
          push_cast; field_simp [show (m : ℝ) + 1 ≠ 0 by positivity], ENNReal.rpow_one]
    refine (h1.trans ((mul_le_mul_right h2 _).trans
      (mul_le_mul_right (mul_le_mul_right h3 _) _))).trans ?_
    rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have h1r : ((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2) ≤
        ((2 ^ (2 ^ s * (j₀ + 1)) : ℕ) : ℝ) ^ ((m : ℝ) / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.pow_le_pow_right zero_lt_two hr_le) (by positivity)
    have h2r : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) :=
      Real.one_le_rpow (by exact_mod_cast Nat.one_le_two_pow) (sub_nonneg.mpr hδ₀_lt.le)
    calc C_triv * ((2 ^ r : ℕ) : ℝ) ^ ((m : ℝ) / 2)
        ≤ C_small * 1 := by
          dsimp only [C_small]; rw [mul_one]
          exact mul_le_mul_of_nonneg_left h1r (by dsimp only [C_triv]; positivity)
      _ ≤ max C_small C_large * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) :=
          mul_le_mul (le_max_left _ _) h2r zero_le_one
            (le_trans (by dsimp only [C_small, C_triv]; positivity) (le_max_left _ _))
  · push Not at hbj
    obtain ⟨g₀, hg₀_supp, hg₀_sum, hg₀_bound⟩ := hcore r hbj f hsupp
    have hsplit : 2 ^ j₀ * 2 ^ (b - j₀) = 2 ^ b := pow_two_split hbj
    let S' : Fin (m + 1) → Finset (ParabGridIdx m (2 ^ j₀ * 2 ^ (b - j₀))) :=
      fun j ↦ (subcapSet j₀ b hbj (τ j)).image (parabCastIdx hsplit.symm)
    let g' : Fin (m + 1) → ParabGridIdx m (2 ^ j₀ * 2 ^ (b - j₀)) →
        𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ) :=
      fun j γ ↦ g₀ j (parabCastIdx hsplit γ)
    have hsum_eq : (fun j (_ : ParabGridIdx m (2 ^ j₀)) ↦ ∑ θ : ParabGridIdx m (2 ^ r), f j θ) =
        (fun j (_ : ParabGridIdx m (2 ^ j₀)) ↦ ∑ γ ∈ S' j, g' j γ) := by
      funext j _
      rw [hg₀_sum j]
      dsimp only [S', g']
      rw [Finset.sum_image (fun _ _ _ _ h ↦ parabCastIdx_injective hsplit.symm h)]
      refine Finset.sum_congr rfl fun γ _ ↦ ?_
      congr 1
    have hsupp' : ∀ j, ∀ γ ∈ S' j, Function.support
        ((𝓕 (g' j γ) : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℂ)) :
          EuclideanSpace ℝ (Fin (m + 1)) → ℂ) ⊆ parabGridCap m (2 ^ j₀ * 2 ^ (b - j₀)) 2 γ := by
      intro j γ hγ
      rcases Finset.mem_image.mp hγ with ⟨α, hα, rfl⟩
      have hca : parabCastIdx hsplit (parabCastIdx hsplit.symm α) = α := by
        funext i; apply Fin.ext; rfl
      dsimp only [g']; rw [hca]
      have h1 := hg₀_supp j α hα
      rwa [parabGridCap_castIdx hsplit.symm]
    rw [hE₀_eq, hsum_eq]
    have hinit_app := hinit (K := 2 ^ j₀) (q_nat := 2 ^ (b - j₀))
      Nat.one_le_two_pow Nat.one_le_two_pow τ S' g' hsupp'
    have hre := parabLatticeAvg_recast hsplit p E_s ((2 ^ b : ℕ) : ℝ) 2 S' g₀
    have hS'_img : (fun j ↦ (S' j).image (parabCastIdx hsplit)) =
        fun j ↦ subcapSet j₀ b hbj (τ j) := by
      funext j; dsimp only [S']; rw [Finset.image_image]
      have hid : parabCastIdx (m := m) hsplit ∘ parabCastIdx hsplit.symm = id := by
        funext α i; apply Fin.ext; rfl
      rw [hid, Finset.image_id]
    rw [hS'_img] at hre
    have hcast_L : ((2 ^ j₀ * 2 ^ (b - j₀) : ℕ) : ℝ) = ((2 ^ b : ℕ) : ℝ) := by
      exact_mod_cast hsplit
    rw [hcast_L] at hinit_app
    change parabLatticeAvg p (E_s + 2) ((2 ^ j₀ : ℕ) : ℝ) 2 (fun j ↦ {τ j})
        (fun j _ ↦ ∑ γ ∈ S' j, g' j γ) ≤ _
    rw [hre] at hinit_app
    rw [ENNReal.ofReal_mul hC_init_pos.le, mul_assoc] at hinit_app
    refine (hinit_app.trans (mul_le_mul_right hg₀_bound _)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC_init_pos.le]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    have : C_init * (C_core * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀)) =
        C_large * ((2 ^ r : ℕ) : ℝ) ^ (α - δ₀) := by dsimp only [C_large]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end MultilinearDecoupling

end MeasureTheory
