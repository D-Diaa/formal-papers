module

public import PaperLib.Dynamics.Homogeneous.Mautner
public import PaperLib.Dynamics.Homogeneous.QuotientMeasure
public import PaperLib.GroupTheory.AsymptoticRigidity.TreeHoweMoore
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Unimodular Haar Measure, Clopen Fundamental Domains, and Factor Ergodicity

This module establishes the measure-theoretic foundations for the Burger--Mozes tree-product
lattices `Λ ≤ burgerMozesAmbient f₀` embedded in `BMGroup f₀`:

1. **Unimodularity of `AltTreeGroup X`** (`3 ≤ Fintype.card X`): the normalized left Haar measure
   `AltTreeGroup.altHaar X` giving mass `1` to the compact open subgroup `ballStab X 0` is both
   right-invariant (`isMulRightInvariant_altHaar`) and inversion-invariant
   (`isInvInvariant_altHaar`), proved directly from `AltTreeGroup.isTopologicallySimple`.
2. **Unique Lattice Factorization and Clopen Fundamental Domain**:
   every element of `BMGroup f₀` factors uniquely as `k * bmEmbed f₀ γ` with `k ∈ BMK f₀` and
   `γ ∈ burgerMozesAmbient f₀`. For every finite-index subgroup `Λ ≤ burgerMozesAmbient f₀`, this
   produces a compact open fundamental domain `bmFundDom f₀ Λ ⊆ BMGroup f₀`, a locally constant
   cocycle `bmCocycle f₀ Λ`, a jointly continuous left action of `BMGroup f₀` on `bmFundDom f₀ Λ`,
   and a `BMGroup f₀`-invariant Borel probability measure `bmQuotMeasure f₀ Λ`.
3. **Factor Ergodicity and Moore Ergodicity**:
   both factors `AltTreeGroup BMA` and `AltTreeGroup (BMB f₀)` act ergodically on
   `(bmFundDom f₀ Λ, bmQuotMeasure f₀ Λ)`, and by `AltTreeGroup.hasHoweMooreProperty` every
   noncompact subgroup of either factor acts ergodically on `(bmFundDom f₀ Λ, bmQuotMeasure f₀ Λ)`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Group.BurgerMozes

/-! ### 1. Normalized Unimodular Haar Measure on `AltTreeGroup X` -/

namespace AltTreeGroup

section AltHaar

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Borel measurable space on `AltTreeGroup X`. -/
instance instMeasurableSpace : MeasurableSpace (AltTreeGroup X) := borel (AltTreeGroup X)

instance instBorelSpace : BorelSpace (AltTreeGroup X) := ⟨rfl⟩

/-- The compact open root stabilizer `ballStab X 0` packaged as a `PositiveCompacts`. -/
def ballStabZeroCompacts :
    TopologicalSpace.PositiveCompacts (AltTreeGroup X) where
  carrier := (ballStab X 0 : Set (AltTreeGroup X))
  isCompact' := isCompact_ballStab_zero
  interior_nonempty' := by
    rw [(isOpen_ballStab 0).interior_eq]
    exact ⟨1, (ballStab X 0).one_mem⟩

/-- Canonical left Haar measure on `AltTreeGroup X`, giving mass `1` to `ballStab X 0`. -/
noncomputable def altHaar : Measure (AltTreeGroup X) :=
  Measure.haarMeasure (ballStabZeroCompacts (X := X))

instance instIsHaarMeasure_altHaar : (altHaar (X := X)).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (ballStabZeroCompacts (X := X))

instance instRegular_altHaar : (altHaar (X := X)).Regular :=
  Measure.regular_haarMeasure

@[simp] lemma altHaar_ballStab_zero :
    altHaar (X := X) (ballStab X 0 : Set (AltTreeGroup X)) = 1 :=
  Measure.haarMeasure_self

/-- `AltTreeGroup X` is unimodular for `|X| ≥ 3`: the normalized Haar measure `altHaar` is
right-invariant. -/
theorem isMulRightInvariant_altHaar (hX : 3 ≤ Fintype.card X) :
    (altHaar (X := X)).IsMulRightInvariant := by
  let μ := altHaar (X := X)
  let K₀ : Set (AltTreeGroup X) := (ballStab X 0 : Set (AltTreeGroup X))
  have hK₀_meas : MeasurableSet K₀ := (isOpen_ballStab 0).measurableSet
  have hmap_fin : ∀ g : AltTreeGroup X, IsFiniteMeasureOnCompacts (μ.map (· * g)) := fun g ↦ by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.map_apply (continuous_mul_const g).measurable hK.measurableSet]
    have hpre : (· * g) ⁻¹' K = (· * g⁻¹) '' K := by ext x; simp
    rw [hpre]
    exact (hK.image (continuous_mul_const g⁻¹)).measure_lt_top
  have hmap_reg : ∀ g : AltTreeGroup X, (μ.map (· * g)).Regular := fun g ↦
    Measure.Regular.map (Homeomorph.mulRight g)
  have hmap_eq : ∀ g : AltTreeGroup X,
      μ.map (· * g) = (Measure.haarScalarFactor (μ.map (· * g)) μ : ℝ≥0∞) • μ := fun g ↦ by
    have _ := hmap_fin g
    have _ := hmap_reg g
    exact Measure.isMulLeftInvariant_eq_smul_of_regular (μ.map (· * g)) μ
  let c : AltTreeGroup X → ℝ≥0 := fun g ↦ Measure.haarScalarFactor (μ.map (· * g)) μ
  have hc_eval : ∀ g : AltTreeGroup X, (c g : ℝ≥0∞) = μ ((· * g) ⁻¹' K₀) := fun g ↦ by
    have h := congrArg (fun ν : Measure (AltTreeGroup X) ↦ ν K₀) (hmap_eq g)
    rw [Measure.map_apply (continuous_mul_const g).measurable hK₀_meas, smul_apply,
      smul_eq_mul, altHaar_ballStab_zero, mul_one] at h
    exact h.symm
  have hc_one : c 1 = 1 := by
    have h := hc_eval 1
    have hpre : (· * (1 : AltTreeGroup X)) ⁻¹' K₀ = K₀ := by ext x; simp
    rw [hpre, show μ K₀ = 1 from altHaar_ballStab_zero] at h
    exact ENNReal.coe_eq_one.mp h
  have hc_mul : ∀ g₁ g₂ : AltTreeGroup X, c (g₁ * g₂) = c g₁ * c g₂ := fun g₁ g₂ ↦ by
    have hfn : (fun x : AltTreeGroup X ↦ x * (g₁ * g₂)) = (· * g₂) ∘ (· * g₁) :=
      funext fun x ↦ (mul_assoc x g₁ g₂).symm
    have hcomp : μ.map (· * (g₁ * g₂)) = (μ.map (· * g₁)).map (· * g₂) := by
      rw [Measure.map_map (continuous_mul_const g₂).measurable (continuous_mul_const g₁).measurable,
        hfn]
    rw [hmap_eq (g₁ * g₂), hmap_eq g₁,
      Measure.map_smul _ (continuous_mul_const g₂).measurable.aemeasurable,
      hmap_eq g₂, smul_smul] at hcomp
    have h := congrArg (fun ν : Measure (AltTreeGroup X) ↦ ν K₀) hcomp
    simp only [smul_apply, smul_eq_mul] at h
    rw [show μ K₀ = 1 from altHaar_ballStab_zero, mul_one, mul_one] at h
    exact_mod_cast h
  let N : Subgroup (AltTreeGroup X) :=
    { carrier := {g | c g = 1}
      one_mem' := hc_one
      mul_mem' := fun {a b} ha hb ↦ by
        change c (a * b) = 1
        rw [hc_mul, ha, hb, mul_one]
      inv_mem' := fun {a} ha ↦ by
        change c a⁻¹ = 1
        have h := hc_mul a a⁻¹
        rw [mul_inv_cancel, hc_one, ha, one_mul] at h
        exact h.symm }
  have hK₀_le : ballStab X 0 ≤ N := fun k hk ↦ by
    change c k = 1
    have h := hc_eval k
    have hpre : (· * k) ⁻¹' K₀ = K₀ := by
      ext x; simp only [mem_preimage, SetLike.mem_coe, K₀]
      exact (ballStab X 0).mul_mem_cancel_right hk
    rw [hpre, show μ K₀ = 1 from altHaar_ballStab_zero] at h
    exact ENNReal.coe_eq_one.mp h
  have hN_open : IsOpen (N : Set (AltTreeGroup X)) := by
    rw [isOpen_iff_mem_nhds]
    intro g hg
    have hsub : (g * ·) '' K₀ ⊆ (N : Set (AltTreeGroup X)) := by
      rintro _ ⟨k, hk, rfl⟩
      exact N.mul_mem hg (hK₀_le hk)
    have hmem : (g * ·) '' K₀ ∈ 𝓝 g := by
      have hopen : IsOpen ((g * ·) '' K₀) :=
        (Homeomorph.mulLeft g).isOpenMap _ (isOpen_ballStab 0)
      exact hopen.mem_nhds ⟨1, (ballStab X 0).one_mem, mul_one g⟩
    exact Filter.mem_of_superset hmem hsub
  have hN_closed : IsClosed (N : Set (AltTreeGroup X)) :=
    Subgroup.isClosed_of_isOpen N hN_open
  have hN_norm : N.Normal := ⟨fun n hn g ↦ by
    change c (g * n * g⁻¹) = 1
    have h1 : c (g * n * g⁻¹) = c g * c n * c g⁻¹ := by rw [hc_mul, hc_mul]
    have h2 : c g * c g⁻¹ = 1 := by rw [← hc_mul, mul_inv_cancel, hc_one]
    rw [h1, hn, mul_one, h2]⟩
  have hN_ne_bot : N ≠ ⊥ := by
    intro hbot
    have h6 : 6 ≤ Fintype.card (X × Bool) := card_prod_bool_ge hX
    have _ : Nontrivial (alternatingGroup (X × Bool)) :=
      alternatingGroup.nontrivial_of_three_le_card (by rw [Nat.card_eq_fintype_card]; omega)
    obtain ⟨σ, hσ⟩ := exists_ne (1 : alternatingGroup (X × Bool))
    have hmem : rootShift σ.1 σ.2 ∈ N :=
      hK₀_le (mem_ballStab_zero_iff.mpr (rootShift_one σ.1 σ.2))
    rw [hbot] at hmem
    have hr1 : rootShift σ.1 σ.2 = 1 := hmem
    have hloc : locPerm (rootShift σ.1 σ.2) 1 = 1 := by rw [hr1, locPerm_one]
    rw [locPerm_rootShift] at hloc
    exact hσ (Subtype.ext hloc)
  have hN_top : N = ⊤ := (isTopologicallySimple hX hN_closed hN_norm).resolve_left hN_ne_bot
  refine ⟨fun g ↦ ?_⟩
  have hg : c g = 1 := by
    have : g ∈ N := by rw [hN_top]; trivial
    exact this
  have h := hmap_eq g
  rw [show Measure.haarScalarFactor (μ.map (· * g)) μ = 1 from hg, ENNReal.coe_one, one_smul] at h
  exact h

/-- `altHaar` is inversion-invariant for `|X| ≥ 3`. -/
theorem isInvInvariant_altHaar (hX : 3 ≤ Fintype.card X) :
    (altHaar (X := X)).IsInvInvariant := by
  have _ := isMulRightInvariant_altHaar hX
  let μ := altHaar (X := X)
  have _ : IsFiniteMeasureOnCompacts μ.inv := by
    refine ⟨fun K hK ↦ ?_⟩
    rw [Measure.inv_apply]
    exact hK.inv.measure_lt_top
  have _ : μ.inv.Regular := Measure.Regular.map (Homeomorph.inv (AltTreeGroup X))
  have heq : μ.inv = (Measure.haarScalarFactor μ.inv μ : ℝ≥0∞) • μ :=
    Measure.isMulLeftInvariant_eq_smul_of_regular μ.inv μ
  have h1 := congrArg (fun ν : Measure (AltTreeGroup X) ↦ ν (ballStab X 0 : Set (AltTreeGroup X)))
    heq
  have hinv_K : (ballStab X 0 : Set (AltTreeGroup X))⁻¹ =
      (ballStab X 0 : Set (AltTreeGroup X)) := by
    ext g; simp
  rw [Measure.inv_apply, hinv_K, smul_apply, smul_eq_mul, altHaar_ballStab_zero,
    mul_one] at h1
  have hc : (Measure.haarScalarFactor μ.inv μ : ℝ≥0∞) = 1 := h1.symm
  rw [hc, one_smul] at heq
  exact ⟨heq⟩

end AltHaar

end AltTreeGroup

/-! ### 2. Product Group `BMGroup f₀`, Product Haar Measure, and Unique Factorization -/

section BMProduct

/-- The ambient product of alternating tree automorphism groups for parameter `f₀`. -/
abbrev BMGroup (f₀ : ℕ) : Type := AltTreeGroup BMA × AltTreeGroup (BMB f₀)

/-- The compact open root-stabilizer subgroup `K₁ × K₂ ≤ BMGroup f₀`. -/
def BMK (f₀ : ℕ) : Subgroup (BMGroup f₀) :=
  (AltTreeGroup.ballStab BMA 0).prod (AltTreeGroup.ballStab (BMB f₀) 0)

lemma mem_BMK_iff {f₀ : ℕ} {g : BMGroup f₀} :
    g ∈ BMK f₀ ↔ g.1 1 = 1 ∧ g.2 1 = 1 := by
  change g.1 ∈ AltTreeGroup.ballStab BMA 0 ∧ g.2 ∈ AltTreeGroup.ballStab (BMB f₀) 0 ↔ _
  rw [AltTreeGroup.mem_ballStab_zero_iff, AltTreeGroup.mem_ballStab_zero_iff]

lemma isOpen_BMK (f₀ : ℕ) : IsOpen (BMK f₀ : Set (BMGroup f₀)) := by
  change IsOpen ((AltTreeGroup.ballStab BMA 0 : Set (AltTreeGroup BMA)) ×ˢ
    (AltTreeGroup.ballStab (BMB f₀) 0 : Set (AltTreeGroup (BMB f₀))))
  exact (AltTreeGroup.isOpen_ballStab 0).prod (AltTreeGroup.isOpen_ballStab 0)

lemma isClosed_BMK (f₀ : ℕ) : IsClosed (BMK f₀ : Set (BMGroup f₀)) := by
  change IsClosed ((AltTreeGroup.ballStab BMA 0 : Set (AltTreeGroup BMA)) ×ˢ
    (AltTreeGroup.ballStab (BMB f₀) 0 : Set (AltTreeGroup (BMB f₀))))
  exact (AltTreeGroup.isClosed_ballStab 0).prod (AltTreeGroup.isClosed_ballStab 0)

lemma isCompact_BMK (f₀ : ℕ) : IsCompact (BMK f₀ : Set (BMGroup f₀)) := by
  change IsCompact ((AltTreeGroup.ballStab BMA 0 : Set (AltTreeGroup BMA)) ×ˢ
    (AltTreeGroup.ballStab (BMB f₀) 0 : Set (AltTreeGroup (BMB f₀))))
  exact AltTreeGroup.isCompact_ballStab_zero.prod AltTreeGroup.isCompact_ballStab_zero

/-- Normalized unimodular product Haar measure on `BMGroup f₀`, giving mass `1` to `BMK f₀`. -/
noncomputable def bmHaar (f₀ : ℕ) : Measure (BMGroup f₀) :=
  (AltTreeGroup.altHaar (X := BMA)).prod (AltTreeGroup.altHaar (X := BMB f₀))

instance instIsMulLeftInvariant_bmHaar (f₀ : ℕ) : (bmHaar f₀).IsMulLeftInvariant := by
  dsimp only [bmHaar]; infer_instance

instance instIsMulRightInvariant_bmHaar (f₀ : ℕ) : (bmHaar f₀).IsMulRightInvariant := by
  have _ : (AltTreeGroup.altHaar (X := BMA)).IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar card_BMA_ge
  have _ : (AltTreeGroup.altHaar (X := BMB f₀)).IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar (by have := card_BMB_ge f₀; omega)
  dsimp only [bmHaar]; infer_instance

instance instIsHaarMeasure_bmHaar (f₀ : ℕ) : (bmHaar f₀).IsHaarMeasure := by
  dsimp only [bmHaar]; infer_instance

instance instInnerRegular_bmHaar (f₀ : ℕ) : (bmHaar f₀).InnerRegular := by
  have _ : SigmaFinite (bmHaar f₀) := by dsimp only [bmHaar]; infer_instance
  infer_instance

@[simp] lemma bmHaar_BMK (f₀ : ℕ) : bmHaar f₀ (BMK f₀ : Set (BMGroup f₀)) = 1 := by
  change ((AltTreeGroup.altHaar (X := BMA)).prod (AltTreeGroup.altHaar (X := BMB f₀)))
    ((AltTreeGroup.ballStab BMA 0 : Set _) ×ˢ (AltTreeGroup.ballStab (BMB f₀) 0 : Set _)) = 1
  rw [Measure.prod_prod, AltTreeGroup.altHaar_ballStab_zero, AltTreeGroup.altHaar_ballStab_zero,
    mul_one]

/-- Diagonal lattice embedding `burgerMozesAmbient f₀ →* BMGroup f₀`. -/
noncomputable def bmEmbed (f₀ : ℕ) : burgerMozesAmbient f₀ →* BMGroup f₀ :=
  (bmProj₁ f₀).prod (bmProj₂ f₀)

@[simp] lemma bmEmbed_fst (f₀ : ℕ) (γ : burgerMozesAmbient f₀) :
    (bmEmbed f₀ γ).1 = bmProj₁ f₀ γ := by
  simp [bmEmbed]

@[simp] lemma bmEmbed_snd (f₀ : ℕ) (γ : burgerMozesAmbient f₀) :
    (bmEmbed f₀ γ).2 = bmProj₂ f₀ γ := by
  simp [bmEmbed]

theorem bmEmbed_injective (f₀ : ℕ) : Function.Injective (bmEmbed f₀) := fun _ _ hab ↦
  bmProj₁_injective f₀ (congrArg Prod.fst hab)

lemma countable_burgerMozesAmbient (f₀ : ℕ) : Countable (burgerMozesAmbient f₀) := by
  have _ : Countable (FreeGroup BMA) :=
    (Function.LeftInverse.injective (g := FreeGroup.mk) (f := FreeGroup.toWord (α := BMA))
      fun _ ↦ FreeGroup.mk_toWord).countable
  have _ : Countable (FreeGroup (BMB f₀)) :=
    (Function.LeftInverse.injective (g := FreeGroup.mk) (f := FreeGroup.toWord (α := BMB f₀))
      fun _ ↦ FreeGroup.mk_toWord).countable
  have hfree := (burgerMozesAmbient_isFreeCocompactTreeProductAction f₀).2.2.2.2.2.2.2.2.1
  let eval : burgerMozesAmbient f₀ → FreeGroup BMA × FreeGroup (BMB f₀) :=
    fun γ ↦ (bmProj₁ f₀ γ 1, bmProj₂ f₀ γ 1)
  refine Function.Injective.countable (f := eval) fun a b hab ↦ ?_
  have hfst : bmProj₁ f₀ a 1 = bmProj₁ f₀ b 1 := (Prod.mk.inj hab).1
  have hsnd : bmProj₂ f₀ a 1 = bmProj₂ f₀ b 1 := (Prod.mk.inj hab).2
  have h1 : bmProj₁ f₀ (a⁻¹ * b) 1 = 1 := by
    rw [map_mul, map_inv]
    change (bmProj₁ f₀ a)⁻¹ (bmProj₁ f₀ b 1) = 1
    rw [← hfst, (bmProj₁ f₀ a).inv_apply_apply]
  have h2 : bmProj₂ f₀ (a⁻¹ * b) 1 = 1 := by
    rw [map_mul, map_inv]
    change (bmProj₂ f₀ a)⁻¹ (bmProj₂ f₀ b 1) = 1
    rw [← hsnd, (bmProj₂ f₀ a).inv_apply_apply]
  exact inv_mul_eq_one.mp (hfree (a⁻¹ * b) 1 1 h1 h2)

lemma bmEmbed_eq_one_of_mem_BMK {f₀ : ℕ} {γ : burgerMozesAmbient f₀} (h : bmEmbed f₀ γ ∈ BMK f₀) :
    γ = 1 := by
  have hfree := (burgerMozesAmbient_isFreeCocompactTreeProductAction f₀).2.2.2.2.2.2.2.2.1
  rw [mem_BMK_iff] at h
  exact hfree γ 1 1 h.1 h.2

/-- Every pair of even vertices `(u, v)` is the image of `(1, 1)` under an element of
`burgerMozesAmbient f₀`. -/
lemma exists_ambient_map_one_eq (f₀ : ℕ) {u : FreeGroup BMA} {v : FreeGroup (BMB f₀)}
    (hu : freeGroupParity BMA u = 1) (hv : freeGroupParity (BMB f₀) v = 1) :
    ∃ γ : burgerMozesAmbient f₀, bmProj₁ f₀ γ 1 = u ∧ bmProj₂ f₀ γ 1 = v := by
  let D := burgerMozesComplex f₀
  let g₁ : burgerMozesAmbient f₀ := ⟨BMWGroup.inl D u, inl_mem_evenSubgroup_of_parity D hu⟩
  let v' : FreeGroup (BMB f₀) := (BMWGroup.pr₂ D g₁.1).symm v
  have hv' : freeGroupParity (BMB f₀) v' = 1 := by
    have hp := BMWGroup.evenSubgroup_preserves_parity₂ g₁.2 v'
    rw [(BMWGroup.pr₂ D g₁.1).apply_symm_apply] at hp
    exact hp.symm.trans hv
  let g₂ : burgerMozesAmbient f₀ := ⟨BMWGroup.inr D v', inr_mem_evenSubgroup_of_parity D hv'⟩
  refine ⟨g₁ * g₂, ?_, ?_⟩
  · change BMWGroup.pr₁ D (BMWGroup.inl D u * BMWGroup.inr D v') 1 = u
    rw [map_mul]
    change BMWGroup.pr₁ D (BMWGroup.inl D u) (BMWGroup.pr₁ D (BMWGroup.inr D v') 1) = u
    rw [BMWGroup.pr₁_inr_one, BMWGroup.pr₁_inl, mul_one]
  · change BMWGroup.pr₂ D (BMWGroup.inl D u * BMWGroup.inr D v') 1 = v
    rw [map_mul]
    change BMWGroup.pr₂ D g₁.1 (BMWGroup.pr₂ D (BMWGroup.inr D v') 1) = v
    rw [BMWGroup.pr₂_inr, mul_one]
    exact (BMWGroup.pr₂ D g₁.1).apply_symm_apply v

/-- Every element of `BMGroup f₀` factors uniquely as `k * bmEmbed f₀ γ` with `k ∈ BMK f₀` and
`γ ∈ burgerMozesAmbient f₀`. -/
theorem bmGroup_unique_decomp (f₀ : ℕ) (g : BMGroup f₀) :
    ∃! p : BMK f₀ × burgerMozesAmbient f₀, g = p.1.1 * bmEmbed f₀ p.2 := by
  have hu : freeGroupParity BMA (g.1⁻¹ 1) = 1 := by
    simpa [map_one] using g.1⁻¹.preserves_parity 1
  have hv : freeGroupParity (BMB f₀) (g.2⁻¹ 1) = 1 := by
    simpa [map_one] using g.2⁻¹.preserves_parity 1
  obtain ⟨γ', hγ'1, hγ'2⟩ := exists_ambient_map_one_eq f₀ hu hv
  let γ : burgerMozesAmbient f₀ := γ'⁻¹
  have hk : g * bmEmbed f₀ γ' ∈ BMK f₀ := by
    rw [mem_BMK_iff]
    refine ⟨?_, ?_⟩
    · change g.1 (bmProj₁ f₀ γ' 1) = 1
      rw [hγ'1, g.1.apply_inv_apply]
    · change g.2 (bmProj₂ f₀ γ' 1) = 1
      rw [hγ'2, g.2.apply_inv_apply]
  refine ⟨(⟨g * bmEmbed f₀ γ', hk⟩, γ), ?_, ?_⟩
  · simp [γ, mul_assoc]
  · rintro ⟨⟨k₁, hk₁⟩, γ₁⟩ heq
    have hmul : bmEmbed f₀ (γ₁ * γ⁻¹) = k₁⁻¹ * (g * bmEmbed f₀ γ') := by
      calc bmEmbed f₀ (γ₁ * γ⁻¹) = bmEmbed f₀ γ₁ * bmEmbed f₀ γ' := by simp [γ, map_mul]
        _ = k₁⁻¹ * (k₁ * bmEmbed f₀ γ₁) * bmEmbed f₀ γ' := by group
        _ = k₁⁻¹ * g * bmEmbed f₀ γ' := by rw [← heq]
        _ = k₁⁻¹ * (g * bmEmbed f₀ γ') := by rw [mul_assoc]
    have hmem : bmEmbed f₀ (γ₁ * γ⁻¹) ∈ BMK f₀ := by
      rw [hmul]; exact (BMK f₀).mul_mem ((BMK f₀).inv_mem hk₁) hk
    have hγeq : γ₁ = γ := mul_inv_eq_one.mp (bmEmbed_eq_one_of_mem_BMK hmem)
    subst hγeq
    have hkeq : k₁ = g * bmEmbed f₀ γ' := by
      calc k₁ = k₁ * bmEmbed f₀ γ * bmEmbed f₀ γ' := by simp [γ, mul_assoc]
        _ = g * bmEmbed f₀ γ' := by rw [← heq]
    exact Prod.ext (Subtype.ext hkeq) rfl

end BMProduct

/-! ### 3. Clopen Fundamental Domain, Cocycle, and Invariant Probability Measure -/

section FundDomain

variable {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀))

/-- The compact open fundamental domain `𝓕 = ⨆_q (BMK f₀ * bmEmbed (Quotient.out q))` for the
right action of `Λ` on `BMGroup f₀`. -/
noncomputable def bmFundDom (f₀ : ℕ) (Λ : Subgroup (burgerMozesAmbient f₀)) :
    Set (BMGroup f₀) :=
  ⋃ q : burgerMozesAmbient f₀ ⧸ Λ,
    (· * bmEmbed f₀ (Quotient.out q)) '' (BMK f₀ : Set (BMGroup f₀))

lemma mem_bmFundDom_iff {x : BMGroup f₀} :
    x ∈ bmFundDom f₀ Λ ↔
      ∃ (q : burgerMozesAmbient f₀ ⧸ Λ) (k : BMK f₀),
        x = k.1 * bmEmbed f₀ (Quotient.out q) := by
  simp only [bmFundDom, mem_iUnion, mem_image, SetLike.mem_coe, Subtype.exists]
  constructor
  · rintro ⟨q, k, hk, rfl⟩; exact ⟨q, k, hk, rfl⟩
  · rintro ⟨q, k, hk, rfl⟩; exact ⟨q, k, hk, rfl⟩

lemma bmFundDom_piece_disjoint :
    Pairwise fun q₁ q₂ : burgerMozesAmbient f₀ ⧸ Λ ↦
      Disjoint ((· * bmEmbed f₀ (Quotient.out q₁)) '' (BMK f₀ : Set (BMGroup f₀)))
        ((· * bmEmbed f₀ (Quotient.out q₂)) '' (BMK f₀ : Set (BMGroup f₀))) := by
  intro q₁ q₂ hne
  rw [Set.disjoint_left]
  rintro x ⟨k₁, hk₁, rfl⟩ ⟨k₂, hk₂, heq⟩
  have huniq := (bmGroup_unique_decomp f₀ (k₁ * bmEmbed f₀ (Quotient.out q₁))).unique
    (y₁ := (⟨k₁, hk₁⟩, Quotient.out q₁)) (y₂ := (⟨k₂, hk₂⟩, Quotient.out q₂)) rfl heq.symm
  have hout : Quotient.out q₁ = Quotient.out q₂ := congrArg Prod.snd huniq
  exact hne (by rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂, hout])

lemma isOpen_bmFundDom : IsOpen (bmFundDom f₀ Λ) :=
  isOpen_iUnion fun q ↦
    (Homeomorph.mulRight (bmEmbed f₀ (Quotient.out q))).isOpenMap _ (isOpen_BMK f₀)

lemma isCompact_bmFundDom [Λ.FiniteIndex] : IsCompact (bmFundDom f₀ Λ) := by
  have _ : Finite (burgerMozesAmbient f₀ ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  exact isCompact_iUnion fun q ↦
    (isCompact_BMK f₀).image (continuous_mul_const (bmEmbed f₀ (Quotient.out q)))

lemma isClosed_bmFundDom [Λ.FiniteIndex] : IsClosed (bmFundDom f₀ Λ) :=
  (isCompact_bmFundDom Λ).isClosed

lemma measurableSet_bmFundDom : MeasurableSet (bmFundDom f₀ Λ) :=
  (isOpen_bmFundDom Λ).measurableSet

instance instCompactSpace_bmFundDom [Λ.FiniteIndex] : CompactSpace (bmFundDom f₀ Λ) :=
  isCompact_iff_compactSpace.mp (isCompact_bmFundDom Λ)

instance instNonempty_bmFundDom : Nonempty (bmFundDom f₀ Λ) :=
  let q₀ : burgerMozesAmbient f₀ ⧸ Λ := QuotientGroup.mk 1
  ⟨⟨bmEmbed f₀ (Quotient.out q₀), (mem_bmFundDom_iff Λ).mpr ⟨q₀, 1, by simp⟩⟩⟩

/-- Every `g : BMGroup f₀` factors uniquely as `x * bmEmbed f₀ lam` with `x ∈ bmFundDom f₀ Λ` and
`lam ∈ Λ`. -/
theorem bmFundDom_unique_decomp (g : BMGroup f₀) :
    ∃! p : bmFundDom f₀ Λ × Λ, g = p.1.1 * bmEmbed f₀ p.2.1 := by
  obtain ⟨⟨k, γ₀⟩, hg, huniq₀⟩ := bmGroup_unique_decomp f₀ g
  let q : burgerMozesAmbient f₀ ⧸ Λ := QuotientGroup.mk γ₀
  let r : burgerMozesAmbient f₀ := Quotient.out q
  have hmemΛ : r⁻¹ * γ₀ ∈ Λ := by
    have hq : (QuotientGroup.mk r : burgerMozesAmbient f₀ ⧸ Λ) = QuotientGroup.mk γ₀ :=
      Quotient.out_eq q
    exact QuotientGroup.eq.mp hq
  let x : bmFundDom f₀ Λ := ⟨k.1 * bmEmbed f₀ r, (mem_bmFundDom_iff Λ).mpr ⟨q, k, rfl⟩⟩
  let lam : Λ := ⟨r⁻¹ * γ₀, hmemΛ⟩
  refine ⟨(x, lam), ?_, ?_⟩
  · change g = k.1 * bmEmbed f₀ r * bmEmbed f₀ (r⁻¹ * γ₀)
    rw [mul_assoc, ← map_mul, mul_inv_cancel_left]
    exact hg
  · rintro ⟨⟨x', hx'⟩, lam'⟩ heq
    obtain ⟨q', k', rfl⟩ := (mem_bmFundDom_iff Λ).mp hx'
    have hprod : g = k'.1 * bmEmbed f₀ (Quotient.out q' * lam'.1) := by
      rw [map_mul, ← mul_assoc]; exact heq
    have h1 := huniq₀ (k', Quotient.out q' * lam'.1) hprod
    have hk' : k' = k := congrArg Prod.fst h1
    have hγ' : Quotient.out q' * lam'.1 = γ₀ := congrArg Prod.snd h1
    have hqq' : q' = q := by
      rw [← Quotient.out_eq q']
      change QuotientGroup.mk (Quotient.out q') = QuotientGroup.mk γ₀
      rw [QuotientGroup.eq, ← hγ', inv_mul_cancel_left]
      exact lam'.2
    subst hqq'
    subst hk'
    have hlam' : lam' = lam := Subtype.ext (by
      change lam'.1 = r⁻¹ * γ₀
      rw [← hγ', inv_mul_cancel_left])
    exact Prod.ext (Subtype.ext rfl) hlam'

lemma bmHaar_bmFundDom [Λ.FiniteIndex] :
    bmHaar f₀ (bmFundDom f₀ Λ) = (Nat.card (burgerMozesAmbient f₀ ⧸ Λ) : ℝ≥0∞) := by
  have _ : Finite (burgerMozesAmbient f₀ ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (burgerMozesAmbient f₀ ⧸ Λ) := Fintype.ofFinite _
  rw [bmFundDom, measure_iUnion (bmFundDom_piece_disjoint Λ) (fun q ↦
    ((Homeomorph.mulRight (bmEmbed f₀ (Quotient.out q))).isOpenMap _
      (isOpen_BMK f₀)).measurableSet)]
  have hpiece : ∀ q : burgerMozesAmbient f₀ ⧸ Λ,
      bmHaar f₀ ((· * bmEmbed f₀ (Quotient.out q)) '' (BMK f₀ : Set (BMGroup f₀))) = 1 := by
    intro q
    have hpre : (· * bmEmbed f₀ (Quotient.out q)) '' (BMK f₀ : Set (BMGroup f₀)) =
        (· * (bmEmbed f₀ (Quotient.out q))⁻¹) ⁻¹' (BMK f₀ : Set (BMGroup f₀)) := by
      ext g
      simp only [mem_image, mem_preimage, SetLike.mem_coe]
      constructor
      · rintro ⟨k, hk, rfl⟩; simpa [mul_assoc] using hk
      · intro h; exact ⟨g * (bmEmbed f₀ (Quotient.out q))⁻¹, h, by simp [mul_assoc]⟩
    rw [hpre, measure_preimage_mul_right, bmHaar_BMK]
  simp_rw [hpiece, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card]

lemma bmHaar_bmFundDom_ne_zero [Λ.FiniteIndex] : bmHaar f₀ (bmFundDom f₀ Λ) ≠ 0 := by
  rw [bmHaar_bmFundDom]
  have _ : Finite (burgerMozesAmbient f₀ ⧸ Λ) := Subgroup.finite_quotient_of_finiteIndex
  have hpos : 0 < Nat.card (burgerMozesAmbient f₀ ⧸ Λ) := Nat.card_pos
  exact_mod_cast hpos.ne'

lemma bmHaar_bmFundDom_ne_top [Λ.FiniteIndex] : bmHaar f₀ (bmFundDom f₀ Λ) ≠ ∞ := by
  rw [bmHaar_bmFundDom]; exact ENNReal.natCast_ne_top _

/-- Left action of `BMGroup f₀` on the fundamental domain `bmFundDom f₀ Λ`. -/
noncomputable def bmFundAction (g : BMGroup f₀) (x : bmFundDom f₀ Λ) : bmFundDom f₀ Λ :=
  (bmFundDom_unique_decomp Λ (g * x.1)).choose.1

/-- Lattice cocycle `BMGroup f₀ × bmFundDom f₀ Λ → Λ` satisfying
`g * x = (bmFundAction Λ g x) * bmEmbed f₀ (bmCocycle Λ g x)`. -/
noncomputable def bmCocycle (g : BMGroup f₀) (x : bmFundDom f₀ Λ) : Λ :=
  (bmFundDom_unique_decomp Λ (g * x.1)).choose.2

lemma bmFundAction_mul_bmCocycle (g : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    g * x.1 = (bmFundAction Λ g x).1 * bmEmbed f₀ (bmCocycle Λ g x).1 :=
  (bmFundDom_unique_decomp Λ (g * x.1)).choose_spec.1

lemma eq_bmFundAction_and_bmCocycle {g : BMGroup f₀} {x y : bmFundDom f₀ Λ} {lam : Λ}
    (h : g * x.1 = y.1 * bmEmbed f₀ lam.1) :
    y = bmFundAction Λ g x ∧ lam = bmCocycle Λ g x := by
  have hpair := (bmFundDom_unique_decomp Λ (g * x.1)).choose_spec.2 (y, lam) h
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

lemma bmFundAction_one (x : bmFundDom f₀ Λ) : bmFundAction Λ 1 x = x :=
  (eq_bmFundAction_and_bmCocycle Λ (lam := 1) (by simp)).1.symm

lemma bmCocycle_one (x : bmFundDom f₀ Λ) : bmCocycle Λ 1 x = 1 :=
  (eq_bmFundAction_and_bmCocycle Λ (y := x) (lam := 1) (by simp)).2.symm

lemma bmFundAction_mul (g₁ g₂ : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    bmFundAction Λ (g₁ * g₂) x = bmFundAction Λ g₁ (bmFundAction Λ g₂ x) := by
  have h : (g₁ * g₂) * x.1 = (bmFundAction Λ g₁ (bmFundAction Λ g₂ x)).1 *
      bmEmbed f₀ (bmCocycle Λ g₁ (bmFundAction Λ g₂ x) * bmCocycle Λ g₂ x).1 := by
    calc (g₁ * g₂) * x.1 = g₁ * (g₂ * x.1) := mul_assoc _ _ _
      _ = g₁ * ((bmFundAction Λ g₂ x).1 * bmEmbed f₀ (bmCocycle Λ g₂ x).1) := by
            rw [bmFundAction_mul_bmCocycle]
      _ = (g₁ * (bmFundAction Λ g₂ x).1) * bmEmbed f₀ (bmCocycle Λ g₂ x).1 := (mul_assoc _ _ _).symm
      _ = ((bmFundAction Λ g₁ (bmFundAction Λ g₂ x)).1 *
            bmEmbed f₀ (bmCocycle Λ g₁ (bmFundAction Λ g₂ x)).1) *
            bmEmbed f₀ (bmCocycle Λ g₂ x).1 := by rw [bmFundAction_mul_bmCocycle]
      _ = _ := by rw [mul_assoc, ← map_mul]; rfl
  exact (eq_bmFundAction_and_bmCocycle Λ h).1.symm

lemma bmCocycle_mul (g₁ g₂ : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    bmCocycle Λ (g₁ * g₂) x = bmCocycle Λ g₁ (bmFundAction Λ g₂ x) * bmCocycle Λ g₂ x := by
  have h : (g₁ * g₂) * x.1 = (bmFundAction Λ g₁ (bmFundAction Λ g₂ x)).1 *
      bmEmbed f₀ (bmCocycle Λ g₁ (bmFundAction Λ g₂ x) * bmCocycle Λ g₂ x).1 := by
    calc (g₁ * g₂) * x.1 = g₁ * (g₂ * x.1) := mul_assoc _ _ _
      _ = g₁ * ((bmFundAction Λ g₂ x).1 * bmEmbed f₀ (bmCocycle Λ g₂ x).1) := by
            rw [bmFundAction_mul_bmCocycle]
      _ = (g₁ * (bmFundAction Λ g₂ x).1) * bmEmbed f₀ (bmCocycle Λ g₂ x).1 := (mul_assoc _ _ _).symm
      _ = ((bmFundAction Λ g₁ (bmFundAction Λ g₂ x)).1 *
            bmEmbed f₀ (bmCocycle Λ g₁ (bmFundAction Λ g₂ x)).1) *
            bmEmbed f₀ (bmCocycle Λ g₂ x).1 := by rw [bmFundAction_mul_bmCocycle]
      _ = _ := by rw [mul_assoc, ← map_mul]; rfl
  exact (eq_bmFundAction_and_bmCocycle Λ h).2.symm

/-- `BMGroup f₀` acts on `bmFundDom f₀ Λ` on the left via `bmFundAction Λ`. -/
noncomputable instance instMulActionBmFundDom : MulAction (BMGroup f₀) (bmFundDom f₀ Λ) where
  smul := bmFundAction Λ
  one_smul := bmFundAction_one Λ
  mul_smul := bmFundAction_mul Λ

lemma smul_bmFundDom_def (g : BMGroup f₀) (x : bmFundDom f₀ Λ) :
    g • x = bmFundAction Λ g x := rfl

/-- The cocycle `bmCocycle Λ` is locally constant on `BMGroup f₀ × bmFundDom f₀ Λ`. -/
theorem isLocallyConstant_bmCocycle :
    IsLocallyConstant (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ bmCocycle Λ p.1 p.2) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  rintro ⟨g₀, x₀⟩
  let lam₀ := bmCocycle Λ g₀ x₀
  let F : BMGroup f₀ × bmFundDom f₀ Λ → BMGroup f₀ :=
    fun p ↦ p.1 * p.2.1 * (bmEmbed f₀ lam₀.1)⁻¹
  have hF_cont : Continuous F :=
    ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul continuous_const)
  have hmem₀ : F (g₀, x₀) ∈ bmFundDom f₀ Λ := by
    have h := bmFundAction_mul_bmCocycle Λ g₀ x₀
    change g₀ * x₀.1 * (bmEmbed f₀ lam₀.1)⁻¹ ∈ bmFundDom f₀ Λ
    rw [h, mul_inv_cancel_right]
    exact (bmFundAction Λ g₀ x₀).2
  have hU : F ⁻¹' bmFundDom f₀ Λ ∈ 𝓝 (g₀, x₀) :=
    ((isOpen_bmFundDom Λ).preimage hF_cont).mem_nhds hmem₀
  filter_upwards [hU] with ⟨g, x⟩ hgx
  have heq : g * x.1 = (⟨F (g, x), hgx⟩ : bmFundDom f₀ Λ).1 * bmEmbed f₀ lam₀.1 := by
    change g * x.1 = g * x.1 * (bmEmbed f₀ lam₀.1)⁻¹ * bmEmbed f₀ lam₀.1
    rw [inv_mul_cancel_right]
  exact (eq_bmFundAction_and_bmCocycle Λ heq).2.symm

/-- The left action of `BMGroup f₀` on `bmFundDom f₀ Λ` is jointly continuous. -/
instance instContinuousSMul_bmFundDom : ContinuousSMul (BMGroup f₀) (bmFundDom f₀ Λ) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    rintro ⟨g₀, x₀⟩
    let lam₀ := bmCocycle Λ g₀ x₀
    have hev : ∀ᶠ p in 𝓝 (g₀, x₀), bmCocycle Λ p.1 p.2 = lam₀ :=
      (isLocallyConstant_bmCocycle Λ).eventually_eq (g₀, x₀)
    have hcont_val : ContinuousAt
        (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ (p.1 • p.2).1) (g₀, x₀) := by
      have hcont_rhs : ContinuousAt
          (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ p.1 * p.2.1 * (bmEmbed f₀ lam₀.1)⁻¹) (g₀, x₀) :=
        ((continuous_fst.mul (continuous_subtype_val.comp continuous_snd)).mul
          continuous_const).continuousAt
      refine hcont_rhs.congr ?_
      filter_upwards [hev] with p hp
      have h := bmFundAction_mul_bmCocycle Λ p.1 p.2
      change p.1 * p.2.1 * (bmEmbed f₀ lam₀.1)⁻¹ = (bmFundAction Λ p.1 p.2).1
      rw [h, ← hp, mul_inv_cancel_right]
    exact Topology.IsInducing.subtypeVal.continuousAt_iff.mpr hcont_val

/-- Normalized `BMGroup f₀`-invariant Borel probability measure on `bmFundDom f₀ Λ`. -/
noncomputable def bmQuotMeasure (f₀ : ℕ) (Λ : Subgroup (burgerMozesAmbient f₀)) :
    Measure (bmFundDom f₀ Λ) :=
  (bmHaar f₀ (bmFundDom f₀ Λ))⁻¹ • (bmHaar f₀).comap Subtype.val

lemma bmQuotMeasure_apply {A : Set (bmFundDom f₀ Λ)} (hA : MeasurableSet A) :
    bmQuotMeasure f₀ Λ A = (bmHaar f₀ (bmFundDom f₀ Λ))⁻¹ * bmHaar f₀ (Subtype.val '' A) := by
  have himg : ∀ s, MeasurableSet s → MeasurableSet ((Subtype.val : bmFundDom f₀ Λ → _) '' s) :=
    fun _ hs ↦
      (MeasurableEmbedding.subtype_coe (measurableSet_bmFundDom Λ)).measurableSet_image.mpr hs
  rw [bmQuotMeasure, smul_apply, smul_eq_mul,
    Measure.comap_apply _ Subtype.val_injective himg _ hA]

instance instIsProbabilityMeasure_bmQuotMeasure [Λ.FiniteIndex] :
    IsProbabilityMeasure (bmQuotMeasure f₀ Λ) where
  measure_univ := by
    rw [bmQuotMeasure_apply Λ MeasurableSet.univ, Subtype.coe_image_univ,
      ENNReal.inv_mul_cancel (bmHaar_bmFundDom_ne_zero Λ) (bmHaar_bmFundDom_ne_top Λ)]

instance instInnerRegular_bmQuotMeasure : (bmQuotMeasure f₀ Λ).InnerRegular := by
  have _ : ((bmHaar f₀).comap (Subtype.val : bmFundDom f₀ Λ → BMGroup f₀)).InnerRegular :=
    Measure.InnerRegular.comap' (bmHaar f₀) (isOpen_bmFundDom Λ).isOpenEmbedding_subtypeVal
  dsimp only [bmQuotMeasure]
  infer_instance

/-- The left action of `BMGroup f₀` on `bmFundDom f₀ Λ` preserves `bmQuotMeasure f₀ Λ`. -/
instance instSMulInvariantMeasure_bmQuotMeasure :
    SMulInvariantMeasure (BMGroup f₀) (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) where
  measure_preimage_smul g A hA := by
    have hsmul_meas : Measurable (fun x : bmFundDom f₀ Λ ↦ g • x) :=
      (continuous_const_smul g).measurable
    rw [bmQuotMeasure_apply Λ (hsmul_meas hA), bmQuotMeasure_apply Λ hA]
    congr 1
    have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
    let U : Λ → Set (bmFundDom f₀ Λ) := fun lam ↦ {x | bmCocycle Λ g x = lam}
    have hU_open : ∀ lam : Λ, IsOpen (U lam) := fun lam ↦ by
      have hloc : IsLocallyConstant (fun x : bmFundDom f₀ Λ ↦ bmCocycle Λ g x) :=
        (isLocallyConstant_bmCocycle Λ).comp_continuous
          (continuous_const.prodMk continuous_id : Continuous fun x : bmFundDom f₀ Λ ↦ (g, x))
      exact hloc.isOpen_fiber lam
    have hU_meas : ∀ lam : Λ, MeasurableSet (U lam) := fun lam ↦ (hU_open lam).measurableSet
    have hU_disj : Pairwise fun lam₁ lam₂ ↦ Disjoint (U lam₁) (U lam₂) := fun lam₁ lam₂ hne ↦
      Set.disjoint_left.mpr fun x h1 h2 ↦ hne (h1.symm.trans h2)
    have hU_cover : (⋃ lam : Λ, U lam) = Set.univ := by ext x; simp [U]
    have hpre_eq : Subtype.val '' ((g • ·) ⁻¹' A) =
        ⋃ lam : Λ, Subtype.val '' (((g • ·) ⁻¹' A) ∩ U lam) := by
      rw [← image_iUnion, ← inter_iUnion, hU_cover, inter_univ]
    have hA_eq : Subtype.val '' A =
        ⋃ lam : Λ, Subtype.val '' (A ∩ ((g • ·) '' U lam)) := by
      rw [← image_iUnion, ← inter_iUnion, ← image_iUnion, hU_cover]
      have hsurj : (g • · : bmFundDom f₀ Λ → bmFundDom f₀ Λ) '' Set.univ = Set.univ := by
        ext y; simp only [mem_image, mem_univ, true_and, iff_true]
        exact ⟨g⁻¹ • y, by rw [← mul_smul, mul_inv_cancel, one_smul]⟩
      rw [hsurj, inter_univ]
    have hpiece : ∀ lam : Λ,
        bmHaar f₀ (Subtype.val '' (((g • ·) ⁻¹' A) ∩ U lam)) =
          bmHaar f₀ (Subtype.val '' (A ∩ ((g • ·) '' U lam))) := fun lam ↦ by
      let φ : BMGroup f₀ → BMGroup f₀ := fun z ↦ g * z * (bmEmbed f₀ lam.1)⁻¹
      have hmp : MeasurePreserving φ (bmHaar f₀) (bmHaar f₀) :=
        (measurePreserving_mul_right (bmHaar f₀) (bmEmbed f₀ lam.1)⁻¹).comp
          (measurePreserving_mul_left (bmHaar f₀) g)
      have hset : Subtype.val '' (((g • ·) ⁻¹' A) ∩ U lam) =
          φ ⁻¹' (Subtype.val '' (A ∩ ((g • ·) '' U lam))) := by
        ext z
        simp only [mem_image, mem_inter_iff, mem_preimage, φ]
        constructor
        · rintro ⟨x, ⟨hxA, hxU⟩, rfl⟩
          refine ⟨g • x, ⟨hxA, ⟨x, hxU, rfl⟩⟩, ?_⟩
          have h := bmFundAction_mul_bmCocycle Λ g x
          change (bmFundAction Λ g x).1 = g * x.1 * (bmEmbed f₀ lam.1)⁻¹
          rw [h, show bmCocycle Λ g x = lam from hxU, mul_inv_cancel_right]
        · rintro ⟨y, ⟨hyA, ⟨x, hxU, hyx⟩⟩, hz⟩
          have h := bmFundAction_mul_bmCocycle Λ g x
          have hyval : y.1 = g * x.1 * (bmEmbed f₀ lam.1)⁻¹ := by
            rw [← hyx]
            change (bmFundAction Λ g x).1 = g * x.1 * (bmEmbed f₀ lam.1)⁻¹
            rw [h, show bmCocycle Λ g x = lam from hxU, mul_inv_cancel_right]
          have hzx : x.1 = z := by
            have h1 : g * x.1 * (bmEmbed f₀ lam.1)⁻¹ = g * z * (bmEmbed f₀ lam.1)⁻¹ :=
              hyval.symm.trans hz
            exact mul_left_cancel (mul_right_cancel h1)
          exact ⟨x, ⟨by rwa [hyx], hxU⟩, hzx⟩
      rw [hset]
      have himg : (g • ·) '' U lam = (g⁻¹ • ·) ⁻¹' U lam := by
        ext y; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← mul_smul, inv_mul_cancel, one_smul]; exact hx,
          fun hy ↦ ⟨g⁻¹ • y, hy, by rw [← mul_smul, mul_inv_cancel, one_smul]⟩⟩
      have hmeas_piece : MeasurableSet (A ∩ (g • ·) '' U lam) :=
        hA.inter (himg ▸ (continuous_const_smul g⁻¹).measurable (hU_meas lam))
      exact hmp.measure_preimage
        ((MeasurableEmbedding.subtype_coe (measurableSet_bmFundDom Λ)).measurableSet_image.mpr
          hmeas_piece).nullMeasurableSet
    rw [hpre_eq, hA_eq, measure_iUnion, measure_iUnion]
    · exact tsum_congr hpiece
    · intro lam₁ lam₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨y₁, ⟨_, ⟨x₁, hx₁, rfl⟩⟩, rfl⟩ ⟨y₂, ⟨_, ⟨x₂, hx₂, hxy⟩⟩, heq⟩
      have hxeq : x₁ = x₂ := by
        have h1 : g • x₁ = g • x₂ := (Subtype.ext heq.symm).trans hxy.symm
        simpa [← mul_smul] using congrArg (g⁻¹ • ·) h1
      exact Set.disjoint_left.mp (hU_disj hne) hx₁ (hxeq ▸ hx₂)
    · intro lam
      have himg : (g • ·) '' U lam = (g⁻¹ • ·) ⁻¹' U lam := by
        ext y; simp only [mem_image, mem_preimage]
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ by rw [← hxy, ← mul_smul, inv_mul_cancel, one_smul]; exact hx,
          fun hy ↦ ⟨g⁻¹ • y, hy, by rw [← mul_smul, mul_inv_cancel, one_smul]⟩⟩
      exact (MeasurableEmbedding.subtype_coe (measurableSet_bmFundDom Λ)).measurableSet_image.mpr
        (hA.inter (himg ▸ (continuous_const_smul g⁻¹).measurable (hU_meas lam)))
    · intro lam₁ lam₂ hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨x₁, ⟨_, hx₁⟩, rfl⟩ ⟨x₂, ⟨_, hx₂⟩, heq⟩
      exact Set.disjoint_left.mp (hU_disj hne) hx₁ (Subtype.ext heq ▸ hx₂)
    · intro lam
      exact (MeasurableEmbedding.subtype_coe (measurableSet_bmFundDom Λ)).measurableSet_image.mpr
        ((hsmul_meas hA).inter (hU_meas lam))

end FundDomain

/-! ### 4. Factor Ergodicity and Moore Ergodicity via Howe--Moore -/

section FactorErgodicity

variable {f₀ : ℕ} (Λ : Subgroup (burgerMozesAmbient f₀))

/-- First-factor left action of `AltTreeGroup BMA` on `bmFundDom f₀ Λ` via `(h₁, 1) • x`. -/
noncomputable instance instMulActionFactor₁ :
    MulAction (AltTreeGroup BMA) (bmFundDom f₀ Λ) where
  smul h₁ x := bmFundAction Λ (h₁, 1) x
  one_smul x := bmFundAction_one Λ x
  mul_smul h₁ h₂ x := by
    change bmFundAction Λ (h₁ * h₂, 1) x = bmFundAction Λ (h₁, 1) (bmFundAction Λ (h₂, 1) x)
    have h : ((h₁ * h₂, (1 : AltTreeGroup (BMB f₀))) : BMGroup f₀) = (h₁, 1) * (h₂, 1) := by
      ext <;> simp
    rw [h, bmFundAction_mul]

/-- Second-factor left action of `AltTreeGroup (BMB f₀)` on `bmFundDom f₀ Λ` via `(1, h₂) • x`. -/
noncomputable instance instMulActionFactor₂ :
    MulAction (AltTreeGroup (BMB f₀)) (bmFundDom f₀ Λ) where
  smul h₂ x := bmFundAction Λ (1, h₂) x
  one_smul x := bmFundAction_one Λ x
  mul_smul h₁ h₂ x := by
    change bmFundAction Λ (1, h₁ * h₂) x = bmFundAction Λ (1, h₁) (bmFundAction Λ (1, h₂) x)
    have h : (((1 : AltTreeGroup BMA), h₁ * h₂) : BMGroup f₀) = (1, h₁) * (1, h₂) := by
      ext <;> simp
    rw [h, bmFundAction_mul]

lemma smul_factor₁_eq (h₁ : AltTreeGroup BMA) (x : bmFundDom f₀ Λ) :
    h₁ • x = ((h₁, (1 : AltTreeGroup (BMB f₀))) : BMGroup f₀) • x := rfl

lemma smul_factor₂_eq (h₂ : AltTreeGroup (BMB f₀)) (x : bmFundDom f₀ Λ) :
    h₂ • x = (((1 : AltTreeGroup BMA), h₂) : BMGroup f₀) • x := rfl

instance instContinuousSMul_factor₁ :
    ContinuousSMul (AltTreeGroup BMA) (bmFundDom f₀ Λ) where
  continuous_smul := by
    have hcont : Continuous (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ p.1 • p.2) :=
      continuous_smul
    exact hcont.comp ((continuous_fst.prodMk continuous_const).prodMk continuous_snd)

instance instContinuousSMul_factor₂ :
    ContinuousSMul (AltTreeGroup (BMB f₀)) (bmFundDom f₀ Λ) where
  continuous_smul := by
    have hcont : Continuous (fun p : BMGroup f₀ × bmFundDom f₀ Λ ↦ p.1 • p.2) :=
      continuous_smul
    exact hcont.comp ((continuous_const.prodMk continuous_fst).prodMk continuous_snd)

instance instSMulInvariantMeasure_factor₁ :
    SMulInvariantMeasure (AltTreeGroup BMA) (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) where
  measure_preimage_smul h₁ _ hA :=
    SMulInvariantMeasure.measure_preimage_smul ((h₁, (1 : AltTreeGroup (BMB f₀))) : BMGroup f₀) hA

instance instSMulInvariantMeasure_factor₂ :
    SMulInvariantMeasure (AltTreeGroup (BMB f₀)) (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) where
  measure_preimage_smul h₂ _ hA :=
    SMulInvariantMeasure.measure_preimage_smul (((1 : AltTreeGroup BMA), h₂) : BMGroup f₀) hA

/-- Helper: if a measurable set `S : Set (AltTreeGroup X)` is a.e. invariant under right
multiplication by a dense subgroup `D`, then `S` is a.e. empty or a.e. univ. -/
private lemma ae_empty_or_univ_of_right_dense_invariant {X : Type*} [Fintype X] [DecidableEq X]
    (hX : 3 ≤ Fintype.card X) {D : Subgroup (AltTreeGroup X)}
    (hdense : D.topologicalClosure = ⊤) {S : Set (AltTreeGroup X)}
    (hS_meas : MeasurableSet S)
    (hS_inv : ∀ d ∈ D, (· * d) ⁻¹' S =ᵐ[AltTreeGroup.altHaar (X := X)] S) :
    S =ᵐ[AltTreeGroup.altHaar (X := X)] (∅ : Set (AltTreeGroup X)) ∨
      S =ᵐ[AltTreeGroup.altHaar (X := X)] Set.univ := by
  have _ : (AltTreeGroup.altHaar (X := X)).IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar hX
  let μ := AltTreeGroup.altHaar (X := X)
  let K₀ : Set (AltTreeGroup X) := (AltTreeGroup.ballStab X 0 : Set (AltTreeGroup X))
  have hK₀_comp : IsCompact K₀ := AltTreeGroup.isCompact_ballStab_zero
  have hK₀_open : IsOpen K₀ := AltTreeGroup.isOpen_ballStab 0
  have hall_inv : ∀ h : AltTreeGroup X, (· * h) ⁻¹' S =ᵐ[μ] S := by
    intro h
    have hloc : ∀ C : Set (AltTreeGroup X), IsCompact C →
        μ (symmDiff ((· * h) ⁻¹' S) S ∩ C) = 0 := fun C hC_comp ↦ by
      let W : Set (AltTreeGroup X) :=
        (fun p : AltTreeGroup X × AltTreeGroup X ↦ p.1 * p.2) '' (C ×ˢ ((h * ·) '' K₀))
      have hW_comp : IsCompact W :=
        (hC_comp.prod (hK₀_comp.image (continuous_const_mul h))).image continuous_mul
      let t : Set (AltTreeGroup X) := S ∩ W
      have ht_meas : NullMeasurableSet t μ :=
        (hS_meas.inter hW_comp.measurableSet).nullMeasurableSet
      have ht_fin : μ t ≠ ∞ :=
        ne_top_of_le_ne_top hW_comp.measure_lt_top.ne (measure_mono inter_subset_right)
      let f : AltTreeGroup X → C(AltTreeGroup X, AltTreeGroup X) :=
        fun k ↦ ⟨(· * k), continuous_mul_const k⟩
      have hf_cont : Continuous f :=
        ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.mul continuous_fst)
      have htend : Tendsto (fun k ↦ μ (symmDiff (f k ⁻¹' t) (f h ⁻¹' t))) (𝓝 h) (𝓝 0) :=
        tendsto_measure_symmDiff_preimage_nhds_zero (hf_cont.tendsto h)
          (Filter.Eventually.of_forall fun k ↦ measurePreserving_mul_right μ k)
          (measurePreserving_mul_right μ h) ht_meas ht_fin
      have hh_cl : h ∈ closure (D : Set (AltTreeGroup X)) := by
        rw [← Subgroup.topologicalClosure_coe, hdense, Subgroup.coe_top]; trivial
      have hU_nhds : (h * ·) '' K₀ ∈ 𝓝 h :=
        ((Homeomorph.mulLeft h).isOpenMap _ hK₀_open).mem_nhds
          ⟨1, (AltTreeGroup.ballStab X 0).one_mem, mul_one h⟩
      refine le_antisymm ?_ zero_le
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      rw [zero_add]
      have hball : {k | μ (symmDiff (f k ⁻¹' t) (f h ⁻¹' t)) < (ε : ℝ≥0∞)} ∈ 𝓝 h :=
        htend.eventually (Iio_mem_nhds (by exact_mod_cast hε))
      obtain ⟨d, ⟨hd_ball, hdU⟩, hdD⟩ :=
        mem_closure_iff_nhds.mp hh_cl _ (Filter.inter_mem hball hU_nhds)
      have hhd_null : μ (symmDiff ((· * d) ⁻¹' S) S) = 0 := by
        have h1 := MeasureTheory.ae_eq_set.mp (hS_inv d hdD)
        rw [symmDiff_def, measure_union_null_iff]; exact h1
      have hsub1 : symmDiff ((· * h) ⁻¹' S) S ∩ C ⊆
          (symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∩ C) ∪ symmDiff ((· * d) ⁻¹' S) S := by
        intro x ⟨hx, hxC⟩
        have htri : symmDiff ((· * h) ⁻¹' S) S ⊆
            symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∪ symmDiff ((· * d) ⁻¹' S) S :=
          symmDiff_triangle _ _ _
        rcases htri hx with hL | hR
        · exact Or.inl ⟨hL, hxC⟩
        · exact Or.inr hR
      have hh_mem_U : h ∈ (h * ·) '' K₀ := ⟨1, (AltTreeGroup.ballStab X 0).one_mem, mul_one h⟩
      have hsub2 : symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∩ C ⊆
          symmDiff (f d ⁻¹' t) (f h ⁻¹' t) := by
        intro x ⟨hx, hxC⟩
        have hxW_h : x * h ∈ W := ⟨(x, h), ⟨hxC, hh_mem_U⟩, rfl⟩
        have hxW_d : x * d ∈ W := ⟨(x, d), ⟨hxC, hdU⟩, rfl⟩
        rw [symmDiff_comm]
        simpa [symmDiff, Set.mem_sdiff, f, t, hxW_h, hxW_d] using hx
      calc μ (symmDiff ((· * h) ⁻¹' S) S ∩ C)
          ≤ μ (symmDiff ((· * h) ⁻¹' S) ((· * d) ⁻¹' S) ∩ C) +
              μ (symmDiff ((· * d) ⁻¹' S) S) :=
            (measure_mono hsub1).trans (measure_union_le _ _)
        _ ≤ μ (symmDiff (f d ⁻¹' t) (f h ⁻¹' t)) + (0 : ℝ≥0∞) := by
            rw [hhd_null]; gcongr
        _ ≤ (ε : ℝ≥0∞) := by rw [add_zero]; exact le_of_lt hd_ball
    obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense (AltTreeGroup X)
    have hcover : (⋃ g ∈ s, (g * ·) '' K₀) = Set.univ := by
      ext x; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      have hopen : IsOpen ((x * ·) '' K₀) := (Homeomorph.mulLeft x).isOpenMap _ hK₀_open
      obtain ⟨g, hgx, hgs⟩ := hs_dense.inter_open_nonempty _ hopen
        ⟨x, 1, (AltTreeGroup.ballStab X 0).one_mem, mul_one x⟩
      rcases hgx with ⟨k, hk, rfl⟩
      exact ⟨x * k, hgs, k⁻¹, (AltTreeGroup.ballStab X 0).inv_mem hk, by group⟩
    rw [MeasureTheory.ae_eq_set, ← measure_union_null_iff, ← symmDiff_def]
    have hsub : symmDiff ((· * h) ⁻¹' S) S ⊆
        ⋃ g ∈ s, symmDiff ((· * h) ⁻¹' S) S ∩ ((g * ·) '' K₀) := by
      intro x hx
      have hmem : x ∈ ⋃ g ∈ s, (g * ·) '' K₀ := by rw [hcover]; trivial
      rcases mem_iUnion₂.mp hmem with ⟨g, hgs, hgx⟩
      exact mem_iUnion₂.mpr ⟨g, hgs, hx, hgx⟩
    exact measure_mono_null hsub ((measure_biUnion_null_iff hs_cnt).mpr fun g _ ↦
      hloc _ (hK₀_comp.image (continuous_const_mul g)))
  let φ : AltTreeGroup X → ℝ := S.indicator 1
  have hφ_meas : Measurable φ := measurable_const.indicator hS_meas
  have hzero_int : ∫⁻ h, ∫⁻ x, ENNReal.ofReal |φ (x * h) - φ x| ∂μ ∂μ = 0 := by
    have hinner : ∀ h : AltTreeGroup X, ∫⁻ x, ENNReal.ofReal |φ (x * h) - φ x| ∂μ = 0 := fun h ↦ by
      refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
        (continuous_abs.measurable.comp
          ((hφ_meas.comp (continuous_mul_const h).measurable).sub hφ_meas)))).mpr ?_
      filter_upwards [hall_inv h] with x hx
      have hiff : x * h ∈ S ↔ x ∈ S := by simpa [mem_preimage] using hx
      by_cases hxS : x ∈ S <;> simp [φ, hxS, hiff]
    simp [hinner]
  have hmeas_prod : Measurable (Function.uncurry fun x h : AltTreeGroup X ↦
      ENNReal.ofReal |φ (x * h) - φ x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
      ((hφ_meas.comp continuous_mul.measurable).sub (hφ_meas.comp measurable_fst)))
  have hswap : ∫⁻ x, ∫⁻ h, ENNReal.ofReal |φ (x * h) - φ x| ∂μ ∂μ = 0 :=
    (lintegral_lintegral_swap hmeas_prod.aemeasurable).trans hzero_int
  have hae_x : ∀ᵐ x ∂μ, ∫⁻ h, ENNReal.ofReal |φ (x * h) - φ x| ∂μ = 0 :=
    (lintegral_eq_zero_iff (hmeas_prod.lintegral_prod_right)).mp hswap
  obtain ⟨x, hx⟩ := hae_x.exists
  have hmeas_sub : Measurable (fun y : AltTreeGroup X ↦ ENNReal.ofReal |φ y - φ x|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hφ_meas.sub measurable_const))
  have hx_mul : ∫⁻ y, ENNReal.ofReal |φ y - φ x| ∂μ = 0 := by
    rw [← (measurePreserving_mul_left μ x).lintegral_comp hmeas_sub]
    exact hx
  have hae_y : ∀ᵐ y ∂μ, φ y = φ x := by
    have h0 := (lintegral_eq_zero_iff hmeas_sub).mp hx_mul
    filter_upwards [h0] with y hy
    have hle : |φ y - φ x| ≤ 0 := ENNReal.ofReal_eq_zero.mp hy
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hle (abs_nonneg _)))
  by_cases hxS : x ∈ S
  · right
    filter_upwards [hae_y] with y hy
    have h1 : φ y = 1 := by simpa [φ, hxS] using hy
    have hyS : y ∈ S := by
      by_contra hnot
      simp [φ, hnot] at h1
    simp [hyS]
  · left
    filter_upwards [hae_y] with y hy
    have h0 : φ y = 0 := by simpa [φ, hxS] using hy
    have hyS : y ∉ S := by
      intro hmem
      simp [φ, hmem] at h0
    simp [hyS]

/-- First factor `AltTreeGroup BMA` acts ergodically on `(bmFundDom f₀ Λ, bmQuotMeasure f₀ Λ)`. -/
theorem ergodicSMul_factor₁ [Λ.FiniteIndex] :
    ErgodicSMul (AltTreeGroup BMA) (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) := by
  refine ⟨fun {A} hA hinv ↦ ?_⟩
  have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
  let μ₁ := AltTreeGroup.altHaar (X := BMA)
  let μ₂ := AltTreeGroup.altHaar (X := BMB f₀)
  have _ : μ₁.IsMulRightInvariant := AltTreeGroup.isMulRightInvariant_altHaar card_BMA_ge
  have _ : μ₂.IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar (by have := card_BMB_ge f₀; omega)
  let B : Set (BMGroup f₀) :=
    ⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' (Subtype.val '' A)
  have hA_val_meas : MeasurableSet (Subtype.val '' A) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_bmFundDom Λ)).measurableSet_image.mpr hA
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun lam ↦ by
    have heq : (· * bmEmbed f₀ lam.1) '' (Subtype.val '' A) =
        (· * (bmEmbed f₀ lam.1)⁻¹) ⁻¹' (Subtype.val '' A) := by
      ext g; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ by rw [← hxg, mul_inv_cancel_right]; exact hx,
        fun h ↦ ⟨g * (bmEmbed f₀ lam.1)⁻¹, h, by simp [mul_assoc]⟩⟩
    rw [heq]; exact (continuous_mul_const _).measurable hA_val_meas
  have hB_inter : B ∩ bmFundDom f₀ Λ = Subtype.val '' A := by
    ext g; simp only [mem_inter_iff, mem_iUnion, mem_image, B]
    constructor
    · rintro ⟨⟨lam, _, ⟨x, hxA, rfl⟩, rfl⟩, hgF⟩
      have hpair := (bmFundDom_unique_decomp Λ (x.1 * bmEmbed f₀ lam.1)).unique
        (y₁ := (x, lam)) (y₂ := (⟨x.1 * bmEmbed f₀ lam.1, hgF⟩, 1)) rfl (by simp)
      have hlam1 : lam = 1 := congrArg Prod.snd hpair
      rw [hlam1]; simp only [OneMemClass.coe_one, map_one, mul_one]
      exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨⟨1, x.1, ⟨x, hxA, rfl⟩, by simp⟩, x.2⟩
  have hB_right : ∀ lam : Λ, (· * bmEmbed f₀ lam.1) ⁻¹' B = B := fun lam ↦ by
    ext g; simp only [mem_preimage, mem_iUnion, mem_image, B]
    constructor
    · rintro ⟨lam', x, hx, heq⟩
      refine ⟨lam' * lam⁻¹, x, hx, ?_⟩
      change x * bmEmbed f₀ (lam'.1 * lam.1⁻¹) = g
      rw [map_mul, map_inv, ← mul_assoc, heq, mul_inv_cancel_right]
    · rintro ⟨lam', x, hx, rfl⟩
      refine ⟨lam' * lam, x, hx, ?_⟩
      change x * bmEmbed f₀ (lam'.1 * lam.1) = x * bmEmbed f₀ lam'.1 * bmEmbed f₀ lam.1
      rw [map_mul, mul_assoc]
  have hB_left₁ : ∀ h₁ : AltTreeGroup BMA, ((h₁, 1) * ·) ⁻¹' B =ᵐ[bmHaar f₀] B := fun h₁ ↦ by
    have hpre_F : (((h₁, 1) * ·) ⁻¹' B) ∩ bmFundDom f₀ Λ = Subtype.val '' ((h₁ • ·) ⁻¹' A) := by
      ext g; simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hgB, hgF⟩
        let x : bmFundDom f₀ Λ := ⟨g, hgF⟩
        have hdecomp := bmFundAction_mul_bmCocycle Λ (h₁, 1) x
        have hmemB : (h₁ • x).1 ∈ B := by
          have h1 : (h₁, 1) * x.1 ∈ B := hgB
          rw [hdecomp] at h1
          exact (Set.ext_iff.mp (hB_right (bmCocycle Λ (h₁, 1) x)) (h₁ • x).1).mp h1
        have hmemA : (h₁ • x).1 ∈ Subtype.val '' A := by
          rw [← hB_inter]; exact ⟨hmemB, (h₁ • x).2⟩
        rcases hmemA with ⟨y, hyA, hyx⟩
        exact ⟨x, Subtype.ext hyx ▸ hyA, rfl⟩
      · rintro ⟨x, hxA, rfl⟩
        refine ⟨?_, x.2⟩
        have hdecomp := bmFundAction_mul_bmCocycle Λ (h₁, 1) x
        rw [hdecomp]
        have hmemB : (h₁ • x).1 ∈ B := by
          have hmem : (h₁ • x).1 ∈ Subtype.val '' A := ⟨h₁ • x, hxA, rfl⟩
          rw [← hB_inter] at hmem
          exact hmem.1
        exact (Set.ext_iff.mp (hB_right (bmCocycle Λ (h₁, 1) x)) (h₁ • x).1).mpr hmemB
    have hnull_F : bmHaar f₀ (symmDiff (((h₁, 1) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) = 0 := by
      have heq_set : symmDiff (((h₁, 1) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ =
          Subtype.val '' (symmDiff ((h₁ • ·) ⁻¹' A) A) := by
        ext g
        have h1 := Set.ext_iff.mp hpre_F g
        have h2 := Set.ext_iff.mp hB_inter g
        simp only [mem_inter_iff, symmDiff, mem_union, Set.mem_sdiff, mem_image] at h1 h2 ⊢
        constructor
        · rintro ⟨⟨hL, hR⟩ | ⟨hL, hR⟩, hgF⟩
          · obtain ⟨x, hx1, rfl⟩ := h1.mp ⟨hL, hgF⟩
            refine ⟨x, Or.inl ⟨hx1, fun hxA ↦ hR (h2.mpr ⟨x, hxA, rfl⟩).1⟩, rfl⟩
          · obtain ⟨x, hx2, rfl⟩ := h2.mp ⟨hL, hgF⟩
            refine ⟨x, Or.inr ⟨hx2, fun hx1 ↦ hR (h1.mpr ⟨x, hx1, rfl⟩).1⟩, rfl⟩
        · rintro ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩, rfl⟩
          · refine ⟨Or.inl ⟨(h1.mpr ⟨x, hx1, rfl⟩).1, fun hB ↦ hx2 ?_⟩, x.2⟩
            obtain ⟨y, hyA, hyx⟩ := h2.mp ⟨hB, x.2⟩
            exact Subtype.ext hyx ▸ hyA
          · refine ⟨Or.inr ⟨(h2.mpr ⟨x, hx1, rfl⟩).1, fun hB ↦ hx2 ?_⟩, x.2⟩
            obtain ⟨y, hy1, hyx⟩ := h1.mp ⟨hB, x.2⟩
            exact Subtype.ext hyx ▸ hy1
      rw [heq_set]
      have h0 : bmQuotMeasure f₀ Λ (symmDiff ((h₁ • ·) ⁻¹' A) A) = 0 :=
        MeasureTheory.ae_eq_set.mp (hinv h₁) |> fun h ↦ by
          rw [symmDiff_def, measure_union_null_iff]; exact h
      have hmeas_sd : MeasurableSet (symmDiff ((h₁ • ·) ⁻¹' A) A) :=
        ((continuous_const_smul h₁).measurable hA).symmDiff hA
      rw [bmQuotMeasure_apply Λ hmeas_sd, mul_eq_zero] at h0
      exact h0.resolve_left (ENNReal.inv_ne_zero.mpr (bmHaar_bmFundDom_ne_top Λ))
    have hcover : (⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' bmFundDom f₀ Λ) = Set.univ := by
      ext g; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      obtain ⟨⟨x, lam⟩, rfl, _⟩ := bmFundDom_unique_decomp Λ g
      exact ⟨lam, x.1, x.2, rfl⟩
    rw [MeasureTheory.ae_eq_set, ← measure_union_null_iff, ← symmDiff_def]
    have hsd_sub : symmDiff (((h₁, 1) * ·) ⁻¹' B) B ⊆
        ⋃ lam : Λ,
          (· * bmEmbed f₀ lam.1) '' (symmDiff (((h₁, 1) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) := by
      intro g hg
      have hmem : g ∈ ⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' bmFundDom f₀ Λ := by rw [hcover]; trivial
      rcases mem_iUnion.mp hmem with ⟨lam, x, hxF, rfl⟩
      refine mem_iUnion.mpr ⟨lam, x, ⟨?_, hxF⟩, rfl⟩
      have h1 : x ∈ ((h₁, 1) * ·) ⁻¹' B ↔ x * bmEmbed f₀ lam.1 ∈ ((h₁, 1) * ·) ⁻¹' B := by
        simp only [mem_preimage]
        rw [← mul_assoc]
        exact (Set.ext_iff.mp (hB_right lam) ((h₁, 1) * x)).symm
      have h2 : x ∈ B ↔ x * bmEmbed f₀ lam.1 ∈ B := (Set.ext_iff.mp (hB_right lam) x).symm
      simpa [symmDiff, Set.mem_sdiff, h1, h2] using hg
    refine measure_mono_null hsd_sub (measure_iUnion_null fun lam ↦ ?_)
    have hpre_lam : (· * bmEmbed f₀ lam.1) ''
          (symmDiff (((h₁, 1) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) =
        (· * (bmEmbed f₀ lam.1)⁻¹) ⁻¹'
          (symmDiff (((h₁, 1) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) := by
      ext g; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ by rw [← hxg, mul_inv_cancel_right]; exact hx,
        fun h ↦ ⟨g * (bmEmbed f₀ lam.1)⁻¹, h, by simp [mul_assoc]⟩⟩
    rw [hpre_lam, measure_preimage_mul_right, hnull_F]
  let fB : BMGroup f₀ → ℝ := B.indicator 1
  have hfB_meas : Measurable fB := measurable_const.indicator hB_meas
  let K₁ : Set (AltTreeGroup BMA) := (AltTreeGroup.ballStab BMA 0 : Set (AltTreeGroup BMA))
  let φ : AltTreeGroup (BMB f₀) → ℝ := fun x₂ ↦ ∫ y₁ in K₁, fB (y₁, x₂) ∂μ₁
  have hφ_meas : Measurable φ := by
    have hsm : StronglyMeasurable (Function.uncurry fun x₂ y₁ ↦ fB (y₁, x₂)) :=
      (hfB_meas.comp (measurable_snd.prodMk measurable_fst)).stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hfB_eq_φ : fB =ᵐ[bmHaar f₀] fun p ↦ φ p.2 := by
    have hzero : ∫⁻ h₁, ∫⁻ p, ENNReal.ofReal |fB ((h₁, 1) * p) - fB p| ∂(bmHaar f₀) ∂μ₁ = 0 := by
      have hinner : ∀ h₁, ∫⁻ p, ENNReal.ofReal |fB ((h₁, 1) * p) - fB p| ∂(bmHaar f₀) = 0 :=
        fun h₁ ↦ by
          refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp
              ((hfB_meas.comp (continuous_const_mul (h₁, 1)).measurable).sub hfB_meas)))).mpr ?_
          filter_upwards [hB_left₁ h₁] with p hp
          have hiff : ((h₁, 1) * p ∈ B) ↔ (p ∈ B) := by simpa [mem_preimage] using hp
          by_cases h : p ∈ B
          · simp [fB, h, hiff.mpr h]
          · simp [fB, h, mt hiff.mp h]
      simp [hinner]
    have hmeas3 : Measurable (Function.uncurry fun (p : BMGroup f₀) (h₁ : AltTreeGroup BMA) ↦
        ENNReal.ofReal |fB (h₁ * p.1, p.2) - fB p|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hfB_meas.comp ((measurable_snd.mul (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))).sub (hfB_meas.comp measurable_fst)))
    have hswap : ∫⁻ p, ∫⁻ h₁, ENNReal.ofReal |fB (h₁ * p.1, p.2) - fB p| ∂μ₁ ∂(bmHaar f₀) = 0 :=
      (lintegral_lintegral_swap hmeas3.aemeasurable).trans hzero
    have hae_p : ∀ᵐ p ∂(bmHaar f₀),
        ∫⁻ h₁, ENNReal.ofReal |fB (h₁ * p.1, p.2) - fB p| ∂μ₁ = 0 :=
      (lintegral_eq_zero_iff hmeas3.lintegral_prod_right).mp hswap
    filter_upwards [hae_p] with ⟨x₁, x₂⟩ hx
    have hmeas_y₁ : Measurable (fun y₁ : AltTreeGroup BMA ↦
        ENNReal.ofReal |fB (y₁, x₂) - fB (x₁, x₂)|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hfB_meas.comp (measurable_id.prodMk measurable_const)).sub measurable_const))
    have hmul : ∫⁻ y₁, ENNReal.ofReal |fB (y₁, x₂) - fB (x₁, x₂)| ∂μ₁ = 0 := by
      rw [← (measurePreserving_mul_right μ₁ x₁).lintegral_comp hmeas_y₁]
      exact hx
    have hae_y₁ : ∀ᵐ y₁ ∂μ₁, fB (y₁, x₂) = fB (x₁, x₂) := by
      have h0 := (lintegral_eq_zero_iff hmeas_y₁).mp hmul
      filter_upwards [h0] with y₁ hy₁
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hy₁) (abs_nonneg _)))
    calc fB (x₁, x₂) = (μ₁ K₁).toReal * fB (x₁, x₂) := by
          rw [AltTreeGroup.altHaar_ballStab_zero]; simp
      _ = ∫ _ in K₁, fB (x₁, x₂) ∂μ₁ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = ∫ y₁ in K₁, fB (y₁, x₂) ∂μ₁ := (integral_congr_ae (ae_restrict_of_ae hae_y₁)).symm
  let S : Set (AltTreeGroup (BMB f₀)) := {x₂ | (1 / 2 : ℝ) < φ x₂}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hφ_meas
  have hB_eq_S : B =ᵐ[bmHaar f₀] Prod.snd ⁻¹' S := by
    filter_upwards [hfB_eq_φ] with p hp
    simp only [mem_preimage, S, Set.mem_ofPred_eq]
    by_cases h : p ∈ B
    · have h1 : (1 : ℝ) = φ p.2 := by simpa [fB, h] using hp
      exact ⟨fun _ ↦ by linarith, fun _ ↦ h⟩
    · have h0 : (0 : ℝ) = φ p.2 := by simpa [fB, h] using hp
      exact ⟨fun hpB ↦ absurd hpB h, fun hgt ↦ by linarith⟩
  have hS_inv : ∀ d ∈ Λ.map (bmProj₂ f₀), (· * d) ⁻¹' S =ᵐ[μ₂] S := by
    rintro _ ⟨γ, hγΛ, rfl⟩
    let lam : Λ := ⟨γ, hγΛ⟩
    have hfB_right : (fun p : BMGroup f₀ ↦ fB (p * bmEmbed f₀ lam.1)) = fB := by
      funext p
      have hiff : p * bmEmbed f₀ lam.1 ∈ B ↔ p ∈ B := Set.ext_iff.mp (hB_right lam) p
      by_cases h : p ∈ B
      · simp [fB, h, hiff.mpr h]
      · simp [fB, h, mt hiff.mp h]
    have hae_prod : (fun p : BMGroup f₀ ↦ φ (p.2 * bmProj₂ f₀ lam.1)) =ᵐ[bmHaar f₀]
        fun p ↦ φ p.2 := by
      have h1 : (fun p : BMGroup f₀ ↦ fB (p * bmEmbed f₀ lam.1)) =ᵐ[bmHaar f₀]
          fun p ↦ φ (p.2 * bmProj₂ f₀ lam.1) :=
        (measurePreserving_mul_right (bmHaar f₀)
          (bmEmbed f₀ lam.1)).quasiMeasurePreserving.ae_eq_comp hfB_eq_φ
      rw [hfB_right] at h1
      exact h1.symm.trans hfB_eq_φ
    have hprod_ae := Measure.ae_ae_of_ae_prod hae_prod
    obtain ⟨_, hx₁⟩ := hprod_ae.exists
    filter_upwards [hx₁] with x₂ hx₂
    have hx₂' : φ (x₂ * bmProj₂ f₀ γ) = φ x₂ := hx₂
    simp only [mem_preimage, S, Set.mem_ofPred_eq, hx₂']
  have hS_dich := ae_empty_or_univ_of_right_dense_invariant (by have := card_BMB_ge f₀; omega)
    (bmProj₂_dense_of_finiteIndex f₀ Λ) hS_meas hS_inv
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases hS_dich with hS0 | hS1
  · left
    rw [MeasureTheory.ae_eq_empty, bmQuotMeasure_apply Λ hA]
    have hB0 : bmHaar f₀ B = 0 := by
      have h1 : B =ᵐ[bmHaar f₀] (∅ : Set (BMGroup f₀)) :=
        hB_eq_S.trans (Measure.quasiMeasurePreserving_snd.preimage_ae_eq hS0)
      exact MeasureTheory.ae_eq_empty.mp h1
    have hsub : Subtype.val '' A ⊆ B := by rw [← hB_inter]; exact inter_subset_left
    rw [measure_mono_null hsub hB0, mul_zero]
  · right
    rw [MeasureTheory.ae_eq_univ, bmQuotMeasure_apply Λ hA.compl]
    have hB1 : bmHaar f₀ Bᶜ = 0 := by
      have h1 : B =ᵐ[bmHaar f₀] (Set.univ : Set (BMGroup f₀)) :=
        hB_eq_S.trans (Measure.quasiMeasurePreserving_snd.preimage_ae_eq hS1)
      exact MeasureTheory.ae_eq_univ.mp h1
    have hsub : Subtype.val '' Aᶜ ⊆ Bᶜ := by
      rintro _ ⟨x, hxAc, rfl⟩ hxB
      have hmem : x.1 ∈ Subtype.val '' A := by rw [← hB_inter]; exact ⟨hxB, x.2⟩
      rcases hmem with ⟨y, hyA, hyx⟩
      exact hxAc (Subtype.ext hyx ▸ hyA)
    rw [measure_mono_null hsub hB1, mul_zero]

/-- Second factor `AltTreeGroup (BMB f₀)` acts ergodically on
`(bmFundDom f₀ Λ, bmQuotMeasure f₀ Λ)`. -/
theorem ergodicSMul_factor₂ [Λ.FiniteIndex] :
    ErgodicSMul (AltTreeGroup (BMB f₀)) (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) := by
  refine ⟨fun {A} hA hinv ↦ ?_⟩
  have _ : Countable (burgerMozesAmbient f₀) := countable_burgerMozesAmbient f₀
  let μ₁ := AltTreeGroup.altHaar (X := BMA)
  let μ₂ := AltTreeGroup.altHaar (X := BMB f₀)
  have _ : μ₁.IsMulRightInvariant := AltTreeGroup.isMulRightInvariant_altHaar card_BMA_ge
  have _ : μ₂.IsMulRightInvariant :=
    AltTreeGroup.isMulRightInvariant_altHaar (by have := card_BMB_ge f₀; omega)
  let B : Set (BMGroup f₀) :=
    ⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' (Subtype.val '' A)
  have hA_val_meas : MeasurableSet (Subtype.val '' A) :=
    (MeasurableEmbedding.subtype_coe (measurableSet_bmFundDom Λ)).measurableSet_image.mpr hA
  have hB_meas : MeasurableSet B := MeasurableSet.iUnion fun lam ↦ by
    have heq : (· * bmEmbed f₀ lam.1) '' (Subtype.val '' A) =
        (· * (bmEmbed f₀ lam.1)⁻¹) ⁻¹' (Subtype.val '' A) := by
      ext g; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ by rw [← hxg, mul_inv_cancel_right]; exact hx,
        fun h ↦ ⟨g * (bmEmbed f₀ lam.1)⁻¹, h, by simp [mul_assoc]⟩⟩
    rw [heq]; exact (continuous_mul_const _).measurable hA_val_meas
  have hB_inter : B ∩ bmFundDom f₀ Λ = Subtype.val '' A := by
    ext g; simp only [mem_inter_iff, mem_iUnion, mem_image, B]
    constructor
    · rintro ⟨⟨lam, _, ⟨x, hxA, rfl⟩, rfl⟩, hgF⟩
      have hpair := (bmFundDom_unique_decomp Λ (x.1 * bmEmbed f₀ lam.1)).unique
        (y₁ := (x, lam)) (y₂ := (⟨x.1 * bmEmbed f₀ lam.1, hgF⟩, 1)) rfl (by simp)
      have hlam1 : lam = 1 := congrArg Prod.snd hpair
      rw [hlam1]; simp only [OneMemClass.coe_one, map_one, mul_one]
      exact ⟨x, hxA, rfl⟩
    · rintro ⟨x, hxA, rfl⟩
      exact ⟨⟨1, x.1, ⟨x, hxA, rfl⟩, by simp⟩, x.2⟩
  have hB_right : ∀ lam : Λ, (· * bmEmbed f₀ lam.1) ⁻¹' B = B := fun lam ↦ by
    ext g; simp only [mem_preimage, mem_iUnion, mem_image, B]
    constructor
    · rintro ⟨lam', x, hx, heq⟩
      refine ⟨lam' * lam⁻¹, x, hx, ?_⟩
      change x * bmEmbed f₀ (lam'.1 * lam.1⁻¹) = g
      rw [map_mul, map_inv, ← mul_assoc, heq, mul_inv_cancel_right]
    · rintro ⟨lam', x, hx, rfl⟩
      refine ⟨lam' * lam, x, hx, ?_⟩
      change x * bmEmbed f₀ (lam'.1 * lam.1) = x * bmEmbed f₀ lam'.1 * bmEmbed f₀ lam.1
      rw [map_mul, mul_assoc]
  have hB_left₂ : ∀ h₂ : AltTreeGroup (BMB f₀), ((1, h₂) * ·) ⁻¹' B =ᵐ[bmHaar f₀] B := fun h₂ ↦ by
    have hpre_F : (((1, h₂) * ·) ⁻¹' B) ∩ bmFundDom f₀ Λ = Subtype.val '' ((h₂ • ·) ⁻¹' A) := by
      ext g; simp only [mem_inter_iff, mem_preimage, mem_image]
      constructor
      · rintro ⟨hgB, hgF⟩
        let x : bmFundDom f₀ Λ := ⟨g, hgF⟩
        have hdecomp := bmFundAction_mul_bmCocycle Λ (1, h₂) x
        have hmemB : (h₂ • x).1 ∈ B := by
          have h1 : (1, h₂) * x.1 ∈ B := hgB
          rw [hdecomp] at h1
          exact (Set.ext_iff.mp (hB_right (bmCocycle Λ (1, h₂) x)) (h₂ • x).1).mp h1
        have hmemA : (h₂ • x).1 ∈ Subtype.val '' A := by
          rw [← hB_inter]; exact ⟨hmemB, (h₂ • x).2⟩
        rcases hmemA with ⟨y, hyA, hyx⟩
        exact ⟨x, Subtype.ext hyx ▸ hyA, rfl⟩
      · rintro ⟨x, hxA, rfl⟩
        refine ⟨?_, x.2⟩
        have hdecomp := bmFundAction_mul_bmCocycle Λ (1, h₂) x
        rw [hdecomp]
        have hmemB : (h₂ • x).1 ∈ B := by
          have hmem : (h₂ • x).1 ∈ Subtype.val '' A := ⟨h₂ • x, hxA, rfl⟩
          rw [← hB_inter] at hmem
          exact hmem.1
        exact (Set.ext_iff.mp (hB_right (bmCocycle Λ (1, h₂) x)) (h₂ • x).1).mpr hmemB
    have hnull_F : bmHaar f₀ (symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) = 0 := by
      have heq_set : symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ =
          Subtype.val '' (symmDiff ((h₂ • ·) ⁻¹' A) A) := by
        ext g
        have h1 := Set.ext_iff.mp hpre_F g
        have h2 := Set.ext_iff.mp hB_inter g
        simp only [mem_inter_iff, symmDiff, mem_union, Set.mem_sdiff, mem_image] at h1 h2 ⊢
        constructor
        · rintro ⟨⟨hL, hR⟩ | ⟨hL, hR⟩, hgF⟩
          · obtain ⟨x, hx1, rfl⟩ := h1.mp ⟨hL, hgF⟩
            refine ⟨x, Or.inl ⟨hx1, fun hxA ↦ hR (h2.mpr ⟨x, hxA, rfl⟩).1⟩, rfl⟩
          · obtain ⟨x, hx2, rfl⟩ := h2.mp ⟨hL, hgF⟩
            refine ⟨x, Or.inr ⟨hx2, fun hx1 ↦ hR (h1.mpr ⟨x, hx1, rfl⟩).1⟩, rfl⟩
        · rintro ⟨x, ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩, rfl⟩
          · refine ⟨Or.inl ⟨(h1.mpr ⟨x, hx1, rfl⟩).1, fun hB ↦ hx2 ?_⟩, x.2⟩
            obtain ⟨y, hyA, hyx⟩ := h2.mp ⟨hB, x.2⟩
            exact Subtype.ext hyx ▸ hyA
          · refine ⟨Or.inr ⟨(h2.mpr ⟨x, hx1, rfl⟩).1, fun hB ↦ hx2 ?_⟩, x.2⟩
            obtain ⟨y, hy1, hyx⟩ := h1.mp ⟨hB, x.2⟩
            exact Subtype.ext hyx ▸ hy1
      rw [heq_set]
      have h0 : bmQuotMeasure f₀ Λ (symmDiff ((h₂ • ·) ⁻¹' A) A) = 0 :=
        MeasureTheory.ae_eq_set.mp (hinv h₂) |> fun h ↦ by
          rw [symmDiff_def, measure_union_null_iff]; exact h
      have hmeas_sd : MeasurableSet (symmDiff ((h₂ • ·) ⁻¹' A) A) :=
        ((continuous_const_smul h₂).measurable hA).symmDiff hA
      rw [bmQuotMeasure_apply Λ hmeas_sd, mul_eq_zero] at h0
      exact h0.resolve_left (ENNReal.inv_ne_zero.mpr (bmHaar_bmFundDom_ne_top Λ))
    have hcover : (⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' bmFundDom f₀ Λ) = Set.univ := by
      ext g; simp only [mem_iUnion, mem_image, mem_univ, iff_true]
      obtain ⟨⟨x, lam⟩, rfl, _⟩ := bmFundDom_unique_decomp Λ g
      exact ⟨lam, x.1, x.2, rfl⟩
    rw [MeasureTheory.ae_eq_set, ← measure_union_null_iff, ← symmDiff_def]
    have hsd_sub : symmDiff (((1, h₂) * ·) ⁻¹' B) B ⊆
        ⋃ lam : Λ,
          (· * bmEmbed f₀ lam.1) '' (symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) := by
      intro g hg
      have hmem : g ∈ ⋃ lam : Λ, (· * bmEmbed f₀ lam.1) '' bmFundDom f₀ Λ := by rw [hcover]; trivial
      rcases mem_iUnion.mp hmem with ⟨lam, x, hxF, rfl⟩
      refine mem_iUnion.mpr ⟨lam, x, ⟨?_, hxF⟩, rfl⟩
      have h1 : x ∈ ((1, h₂) * ·) ⁻¹' B ↔ x * bmEmbed f₀ lam.1 ∈ ((1, h₂) * ·) ⁻¹' B := by
        simp only [mem_preimage]
        rw [← mul_assoc]
        exact (Set.ext_iff.mp (hB_right lam) ((1, h₂) * x)).symm
      have h2 : x ∈ B ↔ x * bmEmbed f₀ lam.1 ∈ B := (Set.ext_iff.mp (hB_right lam) x).symm
      simpa [symmDiff, Set.mem_sdiff, h1, h2] using hg
    refine measure_mono_null hsd_sub (measure_iUnion_null fun lam ↦ ?_)
    have hpre_lam : (· * bmEmbed f₀ lam.1) ''
          (symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) =
        (· * (bmEmbed f₀ lam.1)⁻¹) ⁻¹'
          (symmDiff (((1, h₂) * ·) ⁻¹' B) B ∩ bmFundDom f₀ Λ) := by
      ext g; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxg⟩ ↦ by rw [← hxg, mul_inv_cancel_right]; exact hx,
        fun h ↦ ⟨g * (bmEmbed f₀ lam.1)⁻¹, h, by simp [mul_assoc]⟩⟩
    rw [hpre_lam, measure_preimage_mul_right, hnull_F]
  let fB : BMGroup f₀ → ℝ := B.indicator 1
  have hfB_meas : Measurable fB := measurable_const.indicator hB_meas
  let K₂ : Set (AltTreeGroup (BMB f₀)) :=
    (AltTreeGroup.ballStab (BMB f₀) 0 : Set (AltTreeGroup (BMB f₀)))
  let φ : AltTreeGroup BMA → ℝ := fun x₁ ↦ ∫ y₂ in K₂, fB (x₁, y₂) ∂μ₂
  have hφ_meas : Measurable φ := by
    have hsm : StronglyMeasurable (Function.uncurry fun x₁ y₂ ↦ fB (x₁, y₂)) :=
      hfB_meas.stronglyMeasurable
    exact hsm.integral_prod_right.measurable
  have hfB_eq_φ : fB =ᵐ[bmHaar f₀] fun p ↦ φ p.1 := by
    have hzero : ∫⁻ h₂, ∫⁻ p, ENNReal.ofReal |fB ((1, h₂) * p) - fB p| ∂(bmHaar f₀) ∂μ₂ = 0 := by
      have hinner : ∀ h₂, ∫⁻ p, ENNReal.ofReal |fB ((1, h₂) * p) - fB p| ∂(bmHaar f₀) = 0 :=
        fun h₂ ↦ by
          refine (lintegral_eq_zero_iff (ENNReal.measurable_ofReal.comp
            (continuous_abs.measurable.comp
              ((hfB_meas.comp (continuous_const_mul (1, h₂)).measurable).sub hfB_meas)))).mpr ?_
          filter_upwards [hB_left₂ h₂] with p hp
          have hiff : ((1, h₂) * p ∈ B) ↔ (p ∈ B) := by simpa [mem_preimage] using hp
          by_cases h : p ∈ B
          · simp [fB, h, hiff.mpr h]
          · simp [fB, h, mt hiff.mp h]
      simp [hinner]
    have hmeas3 : Measurable (Function.uncurry fun (p : BMGroup f₀) (h₂ : AltTreeGroup (BMB f₀)) ↦
        ENNReal.ofReal |fB (p.1, h₂ * p.2) - fB p|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hfB_meas.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.mul (measurable_snd.comp measurable_fst)))).sub
          (hfB_meas.comp measurable_fst)))
    have hswap : ∫⁻ p, ∫⁻ h₂, ENNReal.ofReal |fB (p.1, h₂ * p.2) - fB p| ∂μ₂ ∂(bmHaar f₀) = 0 :=
      (lintegral_lintegral_swap hmeas3.aemeasurable).trans hzero
    have hae_p : ∀ᵐ p ∂(bmHaar f₀),
        ∫⁻ h₂, ENNReal.ofReal |fB (p.1, h₂ * p.2) - fB p| ∂μ₂ = 0 :=
      (lintegral_eq_zero_iff hmeas3.lintegral_prod_right).mp hswap
    filter_upwards [hae_p] with ⟨x₁, x₂⟩ hx
    have hmeas_y₂ : Measurable (fun y₂ : AltTreeGroup (BMB f₀) ↦
        ENNReal.ofReal |fB (x₁, y₂) - fB (x₁, x₂)|) :=
      ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp
        ((hfB_meas.comp (measurable_const.prodMk measurable_id)).sub measurable_const))
    have hmul : ∫⁻ y₂, ENNReal.ofReal |fB (x₁, y₂) - fB (x₁, x₂)| ∂μ₂ = 0 := by
      rw [← (measurePreserving_mul_right μ₂ x₂).lintegral_comp hmeas_y₂]
      exact hx
    have hae_y₂ : ∀ᵐ y₂ ∂μ₂, fB (x₁, y₂) = fB (x₁, x₂) := by
      have h0 := (lintegral_eq_zero_iff hmeas_y₂).mp hmul
      filter_upwards [h0] with y₂ hy₂
      exact sub_eq_zero.mp (abs_eq_zero.mp
        (le_antisymm (ENNReal.ofReal_eq_zero.mp hy₂) (abs_nonneg _)))
    calc fB (x₁, x₂) = (μ₂ K₂).toReal * fB (x₁, x₂) := by
          rw [AltTreeGroup.altHaar_ballStab_zero]; simp
      _ = ∫ _ in K₂, fB (x₁, x₂) ∂μ₂ := by rw [setIntegral_const, smul_eq_mul, Measure.real_def]
      _ = ∫ y₂ in K₂, fB (x₁, y₂) ∂μ₂ := (integral_congr_ae (ae_restrict_of_ae hae_y₂)).symm
  let S : Set (AltTreeGroup BMA) := {x₁ | (1 / 2 : ℝ) < φ x₁}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hφ_meas
  have hB_eq_S : B =ᵐ[bmHaar f₀] Prod.fst ⁻¹' S := by
    filter_upwards [hfB_eq_φ] with p hp
    simp only [mem_preimage, S, Set.mem_ofPred_eq]
    by_cases h : p ∈ B
    · have h1 : (1 : ℝ) = φ p.1 := by simpa [fB, h] using hp
      exact ⟨fun _ ↦ by linarith, fun _ ↦ h⟩
    · have h0 : (0 : ℝ) = φ p.1 := by simpa [fB, h] using hp
      exact ⟨fun hpB ↦ absurd hpB h, fun hgt ↦ by linarith⟩
  have hS_inv : ∀ d ∈ Λ.map (bmProj₁ f₀), (· * d) ⁻¹' S =ᵐ[μ₁] S := by
    rintro _ ⟨γ, hγΛ, rfl⟩
    let lam : Λ := ⟨γ, hγΛ⟩
    have hfB_right : (fun p : BMGroup f₀ ↦ fB (p * bmEmbed f₀ lam.1)) = fB := by
      funext p
      have hiff : p * bmEmbed f₀ lam.1 ∈ B ↔ p ∈ B := Set.ext_iff.mp (hB_right lam) p
      by_cases h : p ∈ B
      · simp [fB, h, hiff.mpr h]
      · simp [fB, h, mt hiff.mp h]
    have hae_prod : (fun p : BMGroup f₀ ↦ φ (p.1 * bmProj₁ f₀ lam.1)) =ᵐ[bmHaar f₀]
        fun p ↦ φ p.1 := by
      have h1 : (fun p : BMGroup f₀ ↦ fB (p * bmEmbed f₀ lam.1)) =ᵐ[bmHaar f₀]
          fun p ↦ φ (p.1 * bmProj₁ f₀ lam.1) :=
        (measurePreserving_mul_right (bmHaar f₀)
          (bmEmbed f₀ lam.1)).quasiMeasurePreserving.ae_eq_comp hfB_eq_φ
      rw [hfB_right] at h1
      exact h1.symm.trans hfB_eq_φ
    have hswap_ae := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp hae_prod)
    obtain ⟨_, hx₂⟩ := hswap_ae.exists
    filter_upwards [hx₂] with x₁ hx₁
    have hx₁' : φ (x₁ * bmProj₁ f₀ γ) = φ x₁ := hx₁
    simp only [mem_preimage, S, Set.mem_ofPred_eq, hx₁']
  have hS_dich := ae_empty_or_univ_of_right_dense_invariant card_BMA_ge
    (bmProj₁_dense_of_finiteIndex f₀ Λ) hS_meas hS_inv
  rw [Filter.eventuallyEmptyOrUniv_iff']
  rcases hS_dich with hS0 | hS1
  · left
    rw [MeasureTheory.ae_eq_empty, bmQuotMeasure_apply Λ hA]
    have hB0 : bmHaar f₀ B = 0 := by
      have h1 : B =ᵐ[bmHaar f₀] (∅ : Set (BMGroup f₀)) :=
        hB_eq_S.trans (Measure.quasiMeasurePreserving_fst.preimage_ae_eq hS0)
      exact MeasureTheory.ae_eq_empty.mp h1
    have hsub : Subtype.val '' A ⊆ B := by rw [← hB_inter]; exact inter_subset_left
    rw [measure_mono_null hsub hB0, mul_zero]
  · right
    rw [MeasureTheory.ae_eq_univ, bmQuotMeasure_apply Λ hA.compl]
    have hB1 : bmHaar f₀ Bᶜ = 0 := by
      have h1 : B =ᵐ[bmHaar f₀] (Set.univ : Set (BMGroup f₀)) :=
        hB_eq_S.trans (Measure.quasiMeasurePreserving_fst.preimage_ae_eq hS1)
      exact MeasureTheory.ae_eq_univ.mp h1
    have hsub : Subtype.val '' Aᶜ ⊆ Bᶜ := by
      rintro _ ⟨x, hxAc, rfl⟩ hxB
      have hmem : x.1 ∈ Subtype.val '' A := by rw [← hB_inter]; exact ⟨hxB, x.2⟩
      rcases hmem with ⟨y, hyA, hyx⟩
      exact hxAc (Subtype.ext hyx ▸ hyA)
    rw [measure_mono_null hsub hB1, mul_zero]

/-- **Moore ergodicity on factor 1**: every subgroup `H ≤ AltTreeGroup BMA` contained in no compact
subset acts ergodically on `(bmFundDom f₀ Λ, bmQuotMeasure f₀ Λ)`. -/
theorem ergodicSMul_noncompact_factor₁ [Λ.FiniteIndex] {H : Subgroup (AltTreeGroup BMA)}
    (hH : ∀ K : Set (AltTreeGroup BMA), IsCompact K → ¬ (H : Set (AltTreeGroup BMA)) ⊆ K) :
    ErgodicSMul H (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) := by
  have _ := ergodicSMul_factor₁ Λ
  have hsc := MeasureTheory.isJointlyContinuous_koopmanRep (G := AltTreeGroup BMA)
    (X := bmFundDom f₀ Λ) (ν := bmQuotMeasure f₀ Λ) ℂ ℂ
  have hc0 := ContRepresentation.HasHoweMooreProperty.hasC0MatrixCoeffs_koopmanMeanZeroRep
    (bmQuotMeasure f₀ Λ) (AltTreeGroup.hasHoweMooreProperty.{0} card_BMA_ge) hsc
  exact hc0.ergodicSMul_subgroup hH

/-- **Moore ergodicity on factor 2**: every subgroup `H ≤ AltTreeGroup (BMB f₀)` contained in no
compact subset acts ergodically on `(bmFundDom f₀ Λ, bmQuotMeasure f₀ Λ)`. -/
theorem ergodicSMul_noncompact_factor₂ [Λ.FiniteIndex] {H : Subgroup (AltTreeGroup (BMB f₀))}
    (hH : ∀ K : Set (AltTreeGroup (BMB f₀)), IsCompact K →
      ¬ (H : Set (AltTreeGroup (BMB f₀))) ⊆ K) :
    ErgodicSMul H (bmFundDom f₀ Λ) (bmQuotMeasure f₀ Λ) := by
  have _ := ergodicSMul_factor₂ Λ
  have hsc := MeasureTheory.isJointlyContinuous_koopmanRep (G := AltTreeGroup (BMB f₀))
    (X := bmFundDom f₀ Λ) (ν := bmQuotMeasure f₀ Λ) ℂ ℂ
  have hc0 := ContRepresentation.HasHoweMooreProperty.hasC0MatrixCoeffs_koopmanMeanZeroRep
    (bmQuotMeasure f₀ Λ) (AltTreeGroup.hasHoweMooreProperty.{0} (by have := card_BMB_ge f₀; omega))
    hsc
  exact hc0.ergodicSMul_subgroup hH

end FactorErgodicity

end Group.BurgerMozes
