module

public import PaperLib.Algebra.VectorLattice.Band
public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Algebra.VectorLattice.SupCompletion.Jordan

import Mathlib.Tactic.Linarith

/-!
# Donner Sup-Completion: Operator Extension, Band Projections, and Witnesses

Order-continuous linear operator extension `SupCompletionPos.extendSupPos` /
`SupCompletion.extendSup`, sup-completion band projections `VectorLattice.supBandProj` with
Chebyshev's inequality, and non-vacuity / separation witnesses on `ℝ` and `Fin 2 → ℝ`:

1. **Order-continuous extension (`SupCompletionPos.extendSupPos`, `SupCompletion.extendSup`)**:
   extension preserving `ofPos`, additivity, `ℝ≥0`-homogeneity, monotone nets, and directed sups.
2. **Band projections (`VectorLattice.supBandProj`)**: projection family on `SupCompletionPos E`,
   preserving nonempty suprema, subadditivity on `E⁺`, and Chebyshev's inequality.
3. **Non-vacuity witnesses**: positive and separation witnesses on `ℝ` and `Fin 2 → ℝ`.

## Main declarations

- `VectorLattice.SupCompletionPos.extendSupPos`,
  `VectorLattice.SupCompletionPos.extendSupPos_eq_sSup_of_monotone_net`,
  `VectorLattice.SupCompletionPos.extendSupPos_add`,
  `VectorLattice.SupCompletionPos.extendSupPos_iSup_of_monotone`,
  `VectorLattice.SupCompletion.extendSup`,
  `VectorLattice.SupCompletion.extendSup_add`
- `VectorLattice.supBandProj`, `VectorLattice.supBandProj_sSup`,
  `VectorLattice.supBandProj_add_eq_sup`, `VectorLattice.supBandProj_chebyshev`
- `VectorLattice.supCompletionPos_top_ne_ofPos_real`,
  `VectorLattice.not_isUnit_top_real`, `VectorLattice.supBandProj_chebyshev_fin_two_real`
-/

public section

open scoped NNReal

namespace VectorLattice

open PaperLib.VectorLattice

universe u w

/-! ### Section 1: Order-Continuous Positive Linear Extensions -/

section ExtendSup
variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E]

namespace SupCompletionPos

/-- Canonical extension of a linear operator `T : E →ₗ[ℝ] E` to `SupCompletionPos E`. -/
noncomputable def extendSupPos (T : E →ₗ[ℝ] E) (x : SupCompletionPos E) : SupCompletionPos E :=
  sSup { y : SupCompletionPos E |
    ∃ g : E, ∃ hg : 0 ≤ g, ofPos g hg ≤ x ∧ y = ofPos (T g)⁺ (posPart_nonneg (T g)) }

/-- Definitional unfolding of `SupCompletionPos.extendSupPos`. -/
theorem extendSupPos_def (T : E →ₗ[ℝ] E) (x : SupCompletionPos E) :
    extendSupPos T x = sSup { y : SupCompletionPos E |
      ∃ g : E, ∃ hg : 0 ≤ g, ofPos g hg ≤ x ∧ y = ofPos (T g)⁺ (posPart_nonneg (T g)) } :=
  (rfl)

/-- `extendSupPos T` is monotone on `SupCompletionPos E`. -/
theorem extendSupPos_mono (T : E →ₗ[ℝ] E) {x y : SupCompletionPos E} (hxy : x ≤ y) :
    extendSupPos T x ≤ extendSupPos T y :=
  sSup_le_sSup fun _ ⟨g, hg, hgx, hy⟩ ↦ ⟨g, hg, hgx.trans hxy, hy⟩

/-- `extendSupPos T 0 = 0`. -/
@[simp] theorem extendSupPos_zero (T : E →ₗ[ℝ] E) : extendSupPos T 0 = 0 := by
  refine le_antisymm (sSup_le ?_) bot_le; rintro _ ⟨g, hg, hg0, rfl⟩
  have hg_eq : g = 0 := le_antisymm (by simpa [le_iff_val_le] using hg0) hg
  simp [hg_eq]

/-- On `ofPos g hg`, `extendSupPos T` recovers `ofPos (T g)` when `T` is positive. -/
theorem extendSupPos_ofPos {T : E →ₗ[ℝ] E} (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g)
    {g : E} (hg : 0 ≤ g) : extendSupPos T (ofPos g hg) = ofPos (T g) (hTpos g hg) := by
  refine le_antisymm (sSup_le ?_)
    (le_sSup ⟨g, hg, le_rfl, by simp [posPart_eq_self.mpr (hTpos g hg)]⟩)
  rintro _ ⟨g', hg', hgg, rfl⟩
  have hTle : T g' ≤ T g := by
    have hsub := hTpos (g - g') (sub_nonneg.mpr ((ofPos_le_iff hg' hg).mp hgg))
    rwa [map_sub, sub_nonneg] at hsub
  simpa [posPart_eq_self.mpr (hTpos g' hg')] using
    ofPos_mono (posPart_nonneg (T g')) (hTpos g hg)
      (by simpa [posPart_eq_self.mpr (hTpos g' hg')] using hTle)

omit [Module ℝ E] in
private lemma isLUB_of_monotone_orderTendsto {Γ : Type*} [Preorder Γ]
    [IsDirectedOrder Γ] {y : Γ → E} {a : E} (hy_mono : Monotone y)
    (hy_tend : OrderTendsto y a) : IsLUB (Set.range y) a := by
  obtain ⟨S, _, _, hSglb, hbound⟩ := hy_tend
  refine ⟨?_, fun u hu ↦ sub_nonpos.mp (hSglb.2 fun s hs ↦ ?_)⟩
  · rintro _ ⟨α, rfl⟩; refine sub_nonpos.mp (hSglb.2 fun s hs ↦ ?_)
    obtain ⟨α₀, hα₀⟩ := hbound s hs; obtain ⟨β, hα, hβ⟩ := exists_ge_ge α α₀
    exact (sub_le_sub_right (hy_mono hα) a).trans ((le_abs_self _).trans (hα₀ β hβ))
  · obtain ⟨α₀, hα₀⟩ := hbound s hs
    have h1 : a - y α₀ ≤ s := by simpa [neg_sub] using (neg_le_abs (y α₀ - a)).trans (hα₀ α₀ le_rfl)
    exact (sub_le_sub_left (hu ⟨α₀, rfl⟩) a).trans h1

omit [Module ℝ E] in
private lemma isLUB_add_pair_of_isLUB {Γ₁ Γ₂ : Type*} [Nonempty Γ₁] [Nonempty Γ₂]
    {a₁ : Γ₁ → SupCompletionPos E} {a₂ : Γ₂ → SupCompletionPos E}
    {x₁ x₂ : SupCompletionPos E} (hx₁ : IsLUB (Set.range a₁) x₁)
    (hx₂ : IsLUB (Set.range a₂) x₂) :
    IsLUB (Set.range fun p : Γ₁ × Γ₂ ↦ a₁ p.1 + a₂ p.2) (x₁ + x₂) := by
  refine ⟨by rintro _ ⟨p, rfl⟩; exact add_le_add (hx₁.1 ⟨p.1, rfl⟩) (hx₂.1 ⟨p.2, rfl⟩),
    fun _ hw ↦ ?_⟩
  rw [((isLUB_sSup _).unique hx₂).symm, add_sSup_of_nonempty (Set.range_nonempty _)]
  refine sSup_le ?_; rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩; dsimp only
  rw [((isLUB_sSup _).unique hx₁).symm, sSup_add_of_nonempty (Set.range_nonempty _)]
  exact sSup_le (by rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; exact hw ⟨(i, j), rfl⟩)

/-- `extendSupPos T` preserves least upper bounds of monotone nets across universes. -/
theorem extendSupPos_eq_sSup_of_monotone_net {T : E →ₗ[ℝ] E}
    (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g) (hTcont : IsOrderContinuous T)
    {Γ : Type w} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    {f : Γ → E} (hf_mono : Monotone f) (hf0 : ∀ α : Γ, 0 ≤ f α)
    {x : SupCompletionPos E}
    (hx : IsLUB (Set.range fun α : Γ ↦ ofPos (f α) (hf0 α)) x) :
    IsLUB (Set.range fun α : Γ ↦ ofPos (T (f α)) (hTpos (f α) (hf0 α)))
      (extendSupPos T x) := by
  refine ⟨?_, fun w hw ↦ sSup_le ?_⟩
  · rintro _ ⟨α, rfl⟩; dsimp only; rw [← extendSupPos_ofPos hTpos (hf0 α)]
    exact extendSupPos_mono T (hx.1 ⟨α, rfl⟩)
  · rintro _ ⟨g, hg, hgx, rfl⟩
    have hposEq : ofPos (T g)⁺ (posPart_nonneg (T g)) = ofPos (T g) (hTpos g hg) := by
      ext; simp [posPart_eq_self.mpr (hTpos g hg)]
    rw [hposEq]
    have hTmono : ∀ ⦃a b : E⦄, a ≤ b → T a ≤ T b := fun a b hab ↦ by
      have hsub := hTpos (b - a) (sub_nonneg.mpr hab); rwa [map_sub, sub_nonneg] at hsub
    have hglub : IsLUB (Set.range fun α : Γ ↦ f α ⊓ g) g := by
      refine ⟨by rintro _ ⟨_, rfl⟩; exact inf_le_right, fun u hu ↦ ?_⟩
      have hxval : x.val = sSup (Set.range fun α : Γ ↦ SupCompletion.of (f α)) := by
        rw [((isLUB_sSup _).unique hx).symm, val_sSup_of_nonempty (Set.range_nonempty _),
          ← Set.range_comp]
        simp only [Function.comp_def, val_ofPos]
      have hgmem : g ∈ supClosure (⋃ α : Γ, Set.Iic (f α)) := by
        have hmem := SupCompletion.of_le_iff_mem.mp (val_ofPos g hg ▸ le_iff_val_le.mp hgx)
        rw [hxval, SupCompletion.carrier_sSup_of_nonempty (Set.range_nonempty _),
          Set.biUnion_range] at hmem
        simpa only [SupCompletion.carrier_of] using hmem
      refine mem_supClosure_iff.mp hgmem u fun s hs ↦ ?_
      obtain ⟨α, hα⟩ := Set.mem_iUnion.mp hs
      exact (inf_le_inf_left g hα).trans ((inf_comm g (f α)).le.trans (hu ⟨α, rfl⟩))
    have hdown : TendstoDown (fun α : Γ ↦ g - (f α ⊓ g)) 0 :=
      ⟨fun _ _ hab ↦ sub_le_sub_left (inf_le_inf_right g (hf_mono hab)) g,
        ⟨by rintro _ ⟨_, rfl⟩; exact sub_nonneg.mpr inf_le_right, fun u hu ↦
          (add_le_iff_nonpos_right g).mp (le_sub_iff_add_le.mp
            (hglub.2 (by rintro _ ⟨α, rfl⟩; exact le_sub_comm.mp (hu ⟨α, rfl⟩))))⟩⟩
    have hot : OrderTendsto (fun α : Γ ↦ f α ⊓ g) g := by
      simpa [sub_sub_cancel] using (orderTendsto_const g).sub (OrderTendsto.of_tendstoDown hdown)
    have hTlub : IsLUB (Set.range fun α : Γ ↦ T (f α ⊓ g)) (T g) :=
      isLUB_of_monotone_orderTendsto (fun _ _ hab ↦ hTmono (inf_le_inf_right g (hf_mono hab)))
        (hTcont.orderTendsto hot)
    rw [le_iff_val_le, val_ofPos]
    refine SupCompletion.of_le_iff_mem.mpr (w.val.lub_mem_carrier ?_ hTlub)
    rintro _ ⟨α, rfl⟩
    have hwa := le_iff_val_le.mp (hw ⟨α, rfl⟩)
    rw [val_ofPos] at hwa
    exact w.val.mem_of_le_mem (hTmono inf_le_left) (SupCompletion.of_le_iff_mem.mp hwa)

/-- For positive order-continuous linear operators, `extendSupPos T` is additive. -/
theorem extendSupPos_add {T : E →ₗ[ℝ] E} (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g)
    (hTcont : IsOrderContinuous T) (x y : SupCompletionPos E) :
    extendSupPos T (x + y) = extendSupPos T x + extendSupPos T y := by
  let Γ₁ := { g : E // ∃ hg : 0 ≤ g, ofPos g hg ≤ x }
  let Γ₂ := { h : E // ∃ hh : 0 ≤ h, ofPos h hh ≤ y }
  have hne₁ : Nonempty Γ₁ := ⟨⟨0, le_rfl, by rw [ofPos_zero]; exact bot_le⟩⟩
  have hne₂ : Nonempty Γ₂ := ⟨⟨0, le_rfl, by rw [ofPos_zero]; exact bot_le⟩⟩
  have hdir₁ : IsDirectedOrder Γ₁ := ⟨fun a b ↦ ⟨⟨a.1 ⊔ b.1, a.2.1.trans le_sup_left,
    by rw [ofPos_sup a.2.1 b.2.1]; exact sup_le a.2.2 b.2.2⟩, le_sup_left, le_sup_right⟩⟩
  have hdir₂ : IsDirectedOrder Γ₂ := ⟨fun a b ↦ ⟨⟨a.1 ⊔ b.1, a.2.1.trans le_sup_left,
    by rw [ofPos_sup a.2.1 b.2.1]; exact sup_le a.2.2 b.2.2⟩, le_sup_left, le_sup_right⟩⟩
  have hdirP : IsDirectedOrder (Γ₁ × Γ₂) := ⟨fun p q ↦ by
    obtain ⟨a, ha₁, ha₂⟩ := directed_of (· ≤ ·) p.1 q.1
    obtain ⟨b, hb₁, hb₂⟩ := directed_of (· ≤ ·) p.2 q.2
    exact ⟨(a, b), ⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩⟩
  have hf₁ : IsLUB (Set.range fun a : Γ₁ ↦ ofPos a.1 a.2.1) x :=
    ⟨fun _ ⟨a, ha⟩ ↦ ha ▸ a.2.2, fun _ hw ↦ (isLUB_ofPos_carrier x).2
      (by rintro _ ⟨g, hg, hgx, rfl⟩; exact hw ⟨⟨g, hg, hgx⟩, rfl⟩)⟩
  have hf₂ : IsLUB (Set.range fun b : Γ₂ ↦ ofPos b.1 b.2.1) y :=
    ⟨fun _ ⟨b, hb⟩ ↦ hb ▸ b.2.2, fun _ hw ↦ (isLUB_ofPos_carrier y).2
      (by rintro _ ⟨h, hh, hhy, rfl⟩; exact hw ⟨⟨h, hh, hhy⟩, rfl⟩)⟩
  let f : Γ₁ × Γ₂ → E := fun p ↦ p.1.1 + p.2.1
  have hf0 : ∀ p : Γ₁ × Γ₂, 0 ≤ f p := fun p ↦ add_nonneg p.1.2.1 p.2.2.1
  have hf : IsLUB (Set.range fun p : Γ₁ × Γ₂ ↦ ofPos (f p) (hf0 p)) (x + y) := by
    have heq : (fun p : Γ₁ × Γ₂ ↦ ofPos (f p) (hf0 p)) =
        fun p ↦ ofPos p.1.1 p.1.2.1 + ofPos p.2.1 p.2.2.1 :=
      funext fun p ↦ ofPos_add p.1.2.1 p.2.2.1
    exact heq ▸ isLUB_add_pair_of_isLUB hf₁ hf₂
  have hT₁ := extendSupPos_eq_sSup_of_monotone_net hTpos hTcont (f := fun a : Γ₁ ↦ a.1)
    (fun _ _ h ↦ h) (fun a : Γ₁ ↦ a.2.1) hf₁
  have hT₂ := extendSupPos_eq_sSup_of_monotone_net hTpos hTcont (f := fun b : Γ₂ ↦ b.1)
    (fun _ _ h ↦ h) (fun b : Γ₂ ↦ b.2.1) hf₂
  have hTf := extendSupPos_eq_sSup_of_monotone_net hTpos hTcont (f := f)
    (fun _ _ hpq ↦ add_le_add (Prod.le_def.mp hpq).1 (Prod.le_def.mp hpq).2) hf0 hf
  have hsum : IsLUB (Set.range fun p : Γ₁ × Γ₂ ↦ ofPos (T (f p)) (hTpos _ (hf0 p)))
      (extendSupPos T x + extendSupPos T y) := by
    have heq : (fun p : Γ₁ × Γ₂ ↦ ofPos (T (f p)) (hTpos _ (hf0 p))) =
        fun p ↦ ofPos (T p.1.1) (hTpos _ p.1.2.1) + ofPos (T p.2.1) (hTpos _ p.2.2.1) :=
      funext fun p ↦ by ext; simp [f]
    exact heq ▸ isLUB_add_pair_of_isLUB hT₁ hT₂
  exact hTf.unique hsum

/-- `extendSupPos T` preserves least upper bounds of nonempty upward-directed sets. -/
theorem extendSupPos_isLUB_of_directedOn {T : E →ₗ[ℝ] E}
    (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g) (hTcont : IsOrderContinuous T)
    {S : Set (SupCompletionPos E)} (hSne : S.Nonempty) (hSdir : DirectedOn (· ≤ ·) S)
    {a : SupCompletionPos E} (ha : IsLUB S a) :
    IsLUB (extendSupPos T '' S) (extendSupPos T a) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact extendSupPos_mono T (ha.1 hx), fun w hw ↦ ?_⟩
  let D := { h : E // ∃ hh : 0 ≤ h, ∃ x ∈ S, ofPos h hh ≤ x }
  have ⟨x₀, hx₀⟩ := hSne
  have hDne : Nonempty D := ⟨⟨0, le_rfl, x₀, hx₀, by rw [ofPos_zero]; exact bot_le⟩⟩
  have hDdir : IsDirectedOrder D := ⟨fun h₁ h₂ ↦ by
    obtain ⟨hh₁, x₁, hx₁, hle₁⟩ := h₁.2; obtain ⟨hh₂, x₂, hx₂, hle₂⟩ := h₂.2
    obtain ⟨x₃, hx₃, hx₁₃, hx₂₃⟩ := hSdir x₁ hx₁ x₂ hx₂
    exact ⟨⟨h₁.1 ⊔ h₂.1, hh₁.trans le_sup_left, x₃, hx₃,
      by rw [ofPos_sup hh₁ hh₂]; exact sup_le (hle₁.trans hx₁₃) (hle₂.trans hx₂₃)⟩,
      le_sup_left, le_sup_right⟩⟩
  have halub : IsLUB (Set.range fun α : D ↦ ofPos α.1 α.2.1) a := by
    refine ⟨fun _ ⟨α, hα⟩ ↦ hα ▸ let ⟨_, _, hx, hle⟩ := α.2; hle.trans (ha.1 hx),
      fun z hz ↦ ha.2 fun x hx ↦ ?_⟩
    rw [le_iff_val_le, SupCompletion.le_iff_carrier_subset]; intro b hb
    have hb0 : b⁺ ∈ x.val.carrier :=
      SupCompletion.sup_mem_carrier hb (SupCompletion.nonneg_iff_zero_mem.mp x.nonneg)
    have hle_b : ofPos b⁺ (posPart_nonneg b) ≤ x := by
      rw [le_iff_val_le, val_ofPos]; exact SupCompletion.of_le_iff_mem.mpr hb0
    have hzmem := hz ⟨⟨b⁺, posPart_nonneg b, x, hx, hle_b⟩, rfl⟩
    dsimp only at hzmem; rw [le_iff_val_le, val_ofPos] at hzmem
    exact SupCompletion.mem_of_le_mem (le_posPart b) (SupCompletion.of_le_iff_mem.mp hzmem)
  have hTalub := extendSupPos_eq_sSup_of_monotone_net hTpos hTcont (f := fun α : D ↦ α.1)
    (fun _ _ h ↦ h) (fun α : D ↦ α.2.1) halub
  refine hTalub.2 ?_; rintro _ ⟨α, rfl⟩; dsimp only
  obtain ⟨hα0, x, hx, hle⟩ := α.2
  rw [← extendSupPos_ofPos hTpos hα0]; exact (extendSupPos_mono T hle).trans (hw ⟨x, hx, rfl⟩)

/-- `extendSupPos T` commutes with `iSup` of monotone nets over nonempty directed preorders. -/
theorem extendSupPos_iSup_of_monotone {T : E →ₗ[ℝ] E}
    (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g) (hTcont : IsOrderContinuous T)
    {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {x : ι → SupCompletionPos E} (hx : Monotone x) :
    extendSupPos T (⨆ i : ι, x i) = ⨆ i : ι, extendSupPos T (x i) := by
  have hdir : DirectedOn (· ≤ ·) (Set.range x) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j; exact ⟨x k, ⟨k, rfl⟩, hx hik, hx hjk⟩
  have hlub := extendSupPos_isLUB_of_directedOn hTpos hTcont (Set.range_nonempty x) hdir isLUB_iSup
  rw [← Set.range_comp] at hlub; exact hlub.unique isLUB_iSup

section WithPosSMul
variable [PosSMulMono ℝ E]

/-- `extendSupPos T` is positively homogeneous with respect to `ℝ≥0` scaling. -/
theorem extendSupPos_smul (T : E →ₗ[ℝ] E) (c : ℝ≥0) (x : SupCompletionPos E) :
    extendSupPos T (c • x) = c • extendSupPos T x := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ c from bot_le) with rfl | hc
  · simp [zero_smul]
  · refine le_antisymm (sSup_le ?_) ?_
    · rintro _ ⟨g, hg, hgx, rfl⟩
      have hcinv : 0 ≤ (c : ℝ)⁻¹ • g := smul_nonneg (inv_nonneg.mpr c.coe_nonneg) hg
      have hle : ofPos ((c : ℝ)⁻¹ • g) hcinv ≤ x := le_iff_val_le.mpr
        ((SupCompletion.smul_le_smul_iff_of_pos hc).mp (by
          simpa [val_smul, ofPos_smul, ← mul_smul,
            mul_inv_cancel₀ (NNReal.coe_pos.mpr hc).ne'] using le_iff_val_le.mp hgx))
      have hscaled := smul_le_smul_of_nonneg_left
        (le_sSup ⟨(c : ℝ)⁻¹ • g, hcinv, hle, rfl⟩ : _ ≤ extendSupPos T x)
        (show (0 : ℝ≥0) ≤ c from bot_le)
      have hfin : c • ofPos (T ((c : ℝ)⁻¹ • g))⁺ (posPart_nonneg _) =
          ofPos (T g)⁺ (posPart_nonneg (T g)) := by
        ext; simp only [val_smul, val_ofPos, SupCompletion.of_smul, map_smul]
        rw [← posPart_smul_of_nonneg c.coe_nonneg, ← mul_smul,
          mul_inv_cancel₀ (NNReal.coe_pos.mpr hc).ne', one_smul]
      exact hfin ▸ hscaled
    · rw [extendSupPos_def, smul_sSup_of_pos hc]; refine sSup_le ?_
      rintro _ ⟨_, ⟨g, hg, hgx, rfl⟩, rfl⟩; dsimp only
      have hfin : c • ofPos (T g)⁺ (posPart_nonneg (T g)) =
          ofPos (T ((c : ℝ) • g))⁺ (posPart_nonneg (T ((c : ℝ) • g))) := by
        ext; simp only [val_smul, val_ofPos, SupCompletion.of_smul, map_smul]
        rw [← posPart_smul_of_nonneg c.coe_nonneg]
      exact hfin ▸ le_sSup ⟨(c : ℝ) • g, smul_nonneg c.coe_nonneg hg, by
        simpa [ofPos_smul] using
          smul_le_smul_of_nonneg_left hgx (show (0 : ℝ≥0) ≤ c from bot_le), rfl⟩

end WithPosSMul
end SupCompletionPos

namespace SupCompletion
open SupCompletionPos

/-- Extension of `T : E →ₗ[ℝ] E` to `SupCompletion E` via Jordan decomposition. -/
noncomputable def extendSup (T : E →ₗ[ℝ] E) (f : SupCompletion E) : SupCompletion E :=
  (extendSupPos T (posPart f)).val + of (-T (negPart f))

/-- Definitional unfolding of `SupCompletion.extendSup`. -/
theorem extendSup_def (T : E →ₗ[ℝ] E) (f : SupCompletion E) :
    extendSup T f = (extendSupPos T (posPart f)).val + of (-T (negPart f)) := (rfl)

/-- `extendSup T` agrees with `extendSupPos T` on `SupCompletionPos E`. -/
@[simp] theorem extendSup_coe_pos (T : E →ₗ[ℝ] E) (x : SupCompletionPos E) :
    extendSup T x.val = (extendSupPos T x).val := by simp [extendSup_def]

/-- `extendSup T` agrees with `T` on `SupCompletion.of`. -/
theorem extendSup_of {T : E →ₗ[ℝ] E} (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g) (g : E) :
    extendSup T (of g) = of (T g) := by
  rw [extendSup_def, posPart_of, negPart_of, extendSupPos_ofPos hTpos (posPart_nonneg g),
    val_ofPos, ← of_add, ← map_neg, ← map_add, ← sub_eq_add_neg, posPart_sub_negPart]

/-- `extendSup T 0 = 0`. -/
@[simp] theorem extendSup_zero (T : E →ₗ[ℝ] E) : extendSup T 0 = 0 := by simp [extendSup_def]

/-- `extendSup T` is monotone for positive order-continuous `T`. -/
theorem extendSup_mono {T : E →ₗ[ℝ] E} (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g)
    (hTcont : IsOrderContinuous T) {f₁ f₂ : SupCompletion E} (hf : f₁ ≤ f₂) :
    extendSup T f₁ ≤ extendSup T f₂ := by
  have h1 : (posPart f₁ : SupCompletion E) + of (negPart f₂) ≤
      (posPart f₂ : SupCompletion E) + of (negPart f₁) := by
    rw [← add_of_negPart f₁, ← add_of_negPart f₂]
    calc f₁ + of (negPart f₁) + of (negPart f₂)
        ≤ f₂ + of (negPart f₁) + of (negPart f₂) := add_le_add (add_le_add hf le_rfl) le_rfl
      _ = f₂ + of (negPart f₂) + of (negPart f₁) := by ac_rfl
  have h2 := extendSupPos_mono T (le_iff_val_le.mpr
    (by simpa only [val_add, val_ofPos] using h1) :
    posPart f₁ + ofPos (negPart f₂) (negPart_nonneg f₂) ≤
    posPart f₂ + ofPos (negPart f₁) (negPart_nonneg f₁))
  rw [extendSupPos_add hTpos hTcont, extendSupPos_add hTpos hTcont,
    extendSupPos_ofPos hTpos, extendSupPos_ofPos hTpos] at h2
  have h2v : (extendSupPos T (posPart f₁)).val + of (T (negPart f₂)) ≤
      (extendSupPos T (posPart f₂)).val + of (T (negPart f₁)) := by
    simpa [le_iff_val_le] using h2
  rw [← add_of_le_add_of_iff (g := T (negPart f₁) + T (negPart f₂)), extendSup_def, extendSup_def]
  have hL : (extendSupPos T (posPart f₁)).val + of (-T (negPart f₁)) +
      of (T (negPart f₁) + T (negPart f₂)) =
      (extendSupPos T (posPart f₁)).val + of (T (negPart f₂)) := by
    rw [of_add, add_assoc, ← add_assoc (of (-T (negPart f₁))), ← of_add, neg_add_cancel,
      of_zero, zero_add]
  have hR : (extendSupPos T (posPart f₂)).val + of (-T (negPart f₂)) +
      of (T (negPart f₁) + T (negPart f₂)) =
      (extendSupPos T (posPart f₂)).val + of (T (negPart f₁)) := by
    rw [of_add, add_assoc, add_left_comm (of (-T (negPart f₂))), ← of_add, neg_add_cancel,
      of_zero, add_zero]
  rwa [hL, hR]

/-- `extendSup T` is additive for positive order-continuous `T`. -/
theorem extendSup_add {T : E →ₗ[ℝ] E} (hTpos : ∀ g : E, 0 ≤ g → 0 ≤ T g)
    (hTcont : IsOrderContinuous T) (f₁ f₂ : SupCompletion E) :
    extendSup T (f₁ + f₂) = extendSup T f₁ + extendSup T f₂ := by
  have heq : posPart (f₁ + f₂) + ofPos (negPart f₁ + negPart f₂)
        (add_nonneg (negPart_nonneg f₁) (negPart_nonneg f₂)) =
      posPart f₁ + posPart f₂ + ofPos (negPart (f₁ + f₂)) (negPart_nonneg (f₁ + f₂)) := by
    apply SupCompletionPos.ext
    simp only [val_add, val_ofPos, of_add]
    rw [← add_of_negPart (f₁ + f₂), ← add_of_negPart f₁, ← add_of_negPart f₂]; ac_rfl
  have hpos := congrArg (extendSupPos T) heq
  rw [extendSupPos_add hTpos hTcont, extendSupPos_add hTpos hTcont, extendSupPos_add hTpos hTcont,
    extendSupPos_ofPos hTpos, extendSupPos_ofPos hTpos] at hpos
  have hposVal := congrArg val hpos
  simp only [val_add, val_ofPos, map_add, of_add] at hposVal
  rw [← add_of_eq_add_of_iff (g := T (negPart (f₁ + f₂)) + T (negPart f₁) + T (negPart f₂))]
  simp only [extendSup_def]
  have hL : (extendSupPos T (posPart (f₁ + f₂))).val + of (-T (negPart (f₁ + f₂))) +
      of (T (negPart (f₁ + f₂)) + T (negPart f₁) + T (negPart f₂)) =
      (extendSupPos T (posPart (f₁ + f₂))).val + (of (T (negPart f₁)) + of (T (negPart f₂))) := by
    rw [of_add, of_add, add_assoc (of (T (negPart (f₁ + f₂)))), add_assoc,
      ← add_assoc (of (-T (negPart (f₁ + f₂)))), ← of_add, neg_add_cancel, of_zero, zero_add]
  have hR : (extendSupPos T (posPart f₁)).val + of (-T (negPart f₁)) +
      ((extendSupPos T (posPart f₂)).val + of (-T (negPart f₂))) +
      of (T (negPart (f₁ + f₂)) + T (negPart f₁) + T (negPart f₂)) =
      (extendSupPos T (posPart f₁)).val + (extendSupPos T (posPart f₂)).val +
        of (T (negPart (f₁ + f₂))) := by
    rw [of_add, of_add]
    calc (extendSupPos T (posPart f₁)).val + of (-T (negPart f₁)) +
          ((extendSupPos T (posPart f₂)).val + of (-T (negPart f₂))) +
          (of (T (negPart (f₁ + f₂))) + of (T (negPart f₁)) + of (T (negPart f₂)))
        = (extendSupPos T (posPart f₁)).val + (extendSupPos T (posPart f₂)).val +
            of (T (negPart (f₁ + f₂))) +
            ((of (-T (negPart f₁)) + of (T (negPart f₁))) +
             (of (-T (negPart f₂)) + of (T (negPart f₂)))) := by ac_rfl
      _ = _ := by
            rw [← of_add, neg_add_cancel, of_zero, ← of_add, neg_add_cancel, of_zero,
              add_zero, add_zero]
  rw [hL, hR, hposVal]

section ExtendWithPosSMul
variable [PosSMulMono ℝ E]

/-- `extendSup T` is positively homogeneous with respect to `ℝ≥0` scaling. -/
theorem extendSup_smul (T : E →ₗ[ℝ] E) (c : ℝ≥0) (f : SupCompletion E) :
    extendSup T (c • f) = c • extendSup T f := by
  rw [extendSup_def, extendSup_def, posPart_smul, negPart_smul, extendSupPos_smul, val_smul,
    smul_add, of_smul, map_smul, smul_neg]

end ExtendWithPosSMul
end SupCompletion
end ExtendSup

/-! ### Section 2: Sup-Completion Band Projections and Chebyshev Inequality -/

section SupBandProj
open SupCompletionPos
variable {E : Type u} [AddCommGroup E] [ConditionallyCompleteLattice E] [IsOrderedAddMonoid E]
  [Module ℝ E] [PosSMulMono ℝ E]

/-- Canonical band projection onto the band generated by `{g ≥ 0 | SupCompletion.of g ≤ x.val}`
for `x : SupCompletionPos E`. -/
noncomputable def supBandProj (x : SupCompletionPos E) : E →ₗ[ℝ] E :=
  bandProj (bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ x.val })
    (isProjectionBand_of_conditionallyCompleteLattice (isBand_bandSpan _))

/-- Definitional unfolding of `VectorLattice.supBandProj`. -/
theorem supBandProj_def (x : SupCompletionPos E) :
    supBandProj x = bandProj (bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ x.val })
      (isProjectionBand_of_conditionallyCompleteLattice (isBand_bandSpan _)) := (rfl)

private lemma bandProj_eq_of_band_eq {B₁ B₂ : Submodule ℝ E}
    (hB₁ : IsProjectionBand B₁) (hB₂ : IsProjectionBand B₂) (heq : B₁ = B₂) :
    bandProj B₁ hB₁ = bandProj B₂ hB₂ := by subst heq; rfl

/-- Every `supBandProj x` is a band projection onto a projection band of `E`. -/
theorem isBandProjection_supBandProj (x : SupCompletionPos E) :
    ∃ (B : Submodule ℝ E) (hB : IsProjectionBand B), supBandProj x = bandProj B hB :=
  ⟨bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ x.val },
    isProjectionBand_of_conditionallyCompleteLattice (isBand_bandSpan _), rfl⟩

/-- `supBandProj x` preserves nonnegativity. -/
theorem supBandProj_nonneg (x : SupCompletionPos E) {u : E} (hu : 0 ≤ u) :
    0 ≤ supBandProj x u := bandProj_nonneg _ _ hu

/-- On nonnegative elements, `supBandProj x u ≤ u`. -/
theorem supBandProj_le (x : SupCompletionPos E) {u : E} (hu : 0 ≤ u) :
    supBandProj x u ≤ u := bandProj_le _ _ hu

/-- `supBandProj x` is idempotent. -/
@[simp] theorem supBandProj_idem (x : SupCompletionPos E) (u : E) :
    supBandProj x (supBandProj x u) = supBandProj x u := bandProj_idem _ _ u

/-- `supBandProj x` is monotone in its vector argument. -/
theorem supBandProj_map_mono (x : SupCompletionPos E) {u v : E} (huv : u ≤ v) :
    supBandProj x u ≤ supBandProj x v := bandProj_mono _ _ huv

private lemma bandProj_comp_eq_of_le {B₁ B₂ : Submodule ℝ E}
    (hB₁ : IsProjectionBand B₁) (hB₂ : IsProjectionBand B₂) (hB : B₁ ≤ B₂) (u : E) :
    bandProj B₁ hB₁ (bandProj B₂ hB₂ u) = bandProj B₁ hB₁ u := by
  have hcomp : u - bandProj B₂ hB₂ u ∈ disjointComplement (B₁ : Set E) :=
    disjointComplement_anti (show (B₁ : Set E) ⊆ (B₂ : Set E) from hB)
      (sub_bandProj_mem_disjointComplement B₂ hB₂ u)
  have h0 : bandProj B₁ hB₁ (u - bandProj B₂ hB₂ u) = 0 := (bandProj_eq_zero_iff hB₁).mpr hcomp
  rw [map_sub, sub_eq_zero] at h0; exact h0.symm

/-- `supBandProj` is monotone in `x : SupCompletionPos E` on nonnegative vectors. -/
theorem supBandProj_mono {x y : SupCompletionPos E} (hxy : x ≤ y) {u : E} (hu : 0 ≤ u) :
    supBandProj x u ≤ supBandProj y u := by
  have hB₁₂ : bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ x.val } ≤
      bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ y.val } :=
    (bandSpan_le_iff (isBand_bandSpan _)).mpr fun _ ⟨hg, hgx⟩ ↦
      subset_bandSpan _ ⟨hg, hgx.trans (le_iff_val_le.mp hxy)⟩
  have hmem : supBandProj x u ∈ bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ y.val } :=
    hB₁₂ (bandProj_mem _ _ u)
  have h2 := supBandProj_nonneg y (sub_nonneg.mpr (supBandProj_le x hu))
  rwa [supBandProj_def, map_sub, (bandProj_eq_self_iff _).mpr hmem, sub_nonneg] at h2

/-- `supBandProj 0 = 0`. -/
@[simp] theorem supBandProj_zero : supBandProj (0 : SupCompletionPos E) = 0 := by
  have hB : bandSpan { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ (0 : SupCompletionPos E).val } = ⊥ :=
    le_antisymm ((bandSpan_le_iff isBand_bot).mpr fun _ ⟨hg, hg0⟩ ↦ (Submodule.mem_bot ℝ).mpr
      (le_antisymm (SupCompletion.of.le_iff_le.mp (hg0.trans_eq SupCompletion.of_zero.symm)) hg))
      bot_le
  ext u; rw [supBandProj_def, bandProj_eq_of_band_eq _ isProjectionBand_bot hB,
    (bandProj_eq_zero_iff isProjectionBand_bot).mpr fun _ hy ↦
      ((Submodule.mem_bot ℝ).mp hy) ▸ disjoint_zero_right u, LinearMap.zero_apply]

/-- `supBandProj ⊤ = LinearMap.id`. -/
@[simp] theorem supBandProj_top : supBandProj (⊤ : SupCompletionPos E) = LinearMap.id := by
  let G : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ (⊤ : SupCompletionPos E).val }
  have hB : bandSpan G = ⊤ := le_antisymm le_top fun g _ ↦ by
    simpa [posPart_sub_negPart] using Submodule.sub_mem _
      (subset_bandSpan G ⟨posPart_nonneg g, le_top⟩)
      (subset_bandSpan G ⟨negPart_nonneg g, le_top⟩)
  ext u; rw [supBandProj_def, bandProj_eq_of_band_eq _ isProjectionBand_top hB,
    (bandProj_eq_self_iff isProjectionBand_top).mpr trivial, LinearMap.id_apply]

/-- On `ofPos g hg`, `supBandProj` equals the band projection onto `principalBand g`. -/
theorem supBandProj_ofPos {g : E} (hg : 0 ≤ g) :
    supBandProj (ofPos g hg) =
      bandProj (principalBand g)
        (isProjectionBand_of_conditionallyCompleteLattice (isBand_principalBand g)) := by
  have hB : bandSpan { h : E | 0 ≤ h ∧ SupCompletion.of h ≤ (ofPos g hg).val } =
      principalBand g := by
    refine le_antisymm ((bandSpan_le_iff (isBand_principalBand g)).mpr fun h ⟨hh, hhg⟩ ↦ ?_)
      ((principalBand_le_iff (isBand_bandSpan _)).mpr
        (subset_bandSpan _ ⟨hg, val_ofPos g hg ▸ le_rfl⟩))
    have hle : |h| ≤ |g| := by rw [abs_of_nonneg hh, abs_of_nonneg hg]; simpa using hhg
    exact (isBand_principalBand g).isOrderIdeal hle (mem_principalBand_self g)
  rw [supBandProj_def, bandProj_eq_of_band_eq _ _ hB]

/-- Positive `ℝ≥0` scaling leaves `supBandProj` invariant. -/
theorem supBandProj_smul_of_pos {c : ℝ≥0} (hc : 0 < c) (x : SupCompletionPos E) :
    supBandProj (c • x) = supBandProj x := by
  let Gx : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ x.val }
  let Gcx : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ (c • x).val }
  have hB : bandSpan Gcx = bandSpan Gx := by
    refine le_antisymm ((bandSpan_le_iff (isBand_bandSpan Gx)).mpr fun g ⟨hg, hgcx⟩ ↦ ?_)
      ((bandSpan_le_iff (isBand_bandSpan Gcx)).mpr fun g ⟨hg, hgx⟩ ↦ ?_)
    · have hinv : (c : ℝ)⁻¹ • g ∈ Gx := ⟨smul_nonneg (inv_nonneg.mpr c.coe_nonneg) hg, by
        rw [val_smul] at hgcx
        rw [← SupCompletion.smul_le_smul_iff_of_pos hc, SupCompletion.of_smul, ← mul_smul,
          mul_inv_cancel₀ (NNReal.coe_pos.mpr hc).ne', one_smul]
        exact hgcx⟩
      simpa [← mul_smul, mul_inv_cancel₀ (NNReal.coe_pos.mpr hc).ne'] using
        (bandSpan Gx).smul_mem (c : ℝ) (subset_bandSpan Gx hinv)
    · have hmul : (c : ℝ) • g ∈ Gcx := ⟨smul_nonneg c.coe_nonneg hg, by
        simpa [← SupCompletion.of_smul] using
          smul_le_smul_of_nonneg_left hgx (show (0 : ℝ≥0) ≤ c from bot_le)⟩
      simpa [← mul_smul, inv_mul_cancel₀ (NNReal.coe_pos.mpr hc).ne'] using
        (bandSpan Gcx).smul_mem (c : ℝ)⁻¹ (subset_bandSpan Gcx hmul)
  rw [supBandProj_def, bandProj_eq_of_band_eq _
    (isProjectionBand_of_conditionallyCompleteLattice (isBand_bandSpan Gx)) hB, ← supBandProj_def]

/-- `supBandProj` preserves arbitrary nonempty suprema on nonnegative elements. -/
theorem supBandProj_sSup {S : Set (SupCompletionPos E)} (hS : S.Nonempty) {u : E}
    (hu : 0 ≤ u) : IsLUB ((fun x ↦ supBandProj x u) '' S) (supBandProj (sSup S) u) := by
  refine ⟨by rintro _ ⟨x, hx, rfl⟩; exact supBandProj_mono (le_sSup hx) hu, fun v hv ↦ ?_⟩
  by_contra hnot
  set w := supBandProj (sSup S) u; set c := (w - v)⁺
  have hc_pos : 0 < c := lt_of_le_of_ne (posPart_nonneg _) fun hc0 ↦
    hnot (sub_nonpos.mp (posPart_eq_zero.mp hc0.symm))
  have ⟨x₀, hx₀⟩ := hS
  have hv0 : 0 ≤ v := (supBandProj_nonneg x₀ hu).trans (hv ⟨x₀, hx₀, rfl⟩)
  let Gz : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ (sSup S).val }
  have hc_mem : c ∈ bandSpan Gz := (isBand_bandSpan Gz).isOrderIdeal.mem_of_nonneg_of_le
    hc_pos.le (sup_le (sub_le_self w hv0) (supBandProj_nonneg (sSup S) hu)) (bandProj_mem _ _ u)
  have hex_g : ∃ g ∈ Gz, 0 < c ⊓ g := by
    by_contra hno; push Not at hno
    have hdisj : Gz ⊆ (disjointComplementSubmodule {c} : Set E) := fun g hg z hz ↦ by
      rw [Set.mem_singleton_iff.mp hz, disjoint_iff_of_nonneg hg.1 hc_pos.le]
      exact ((le_inf hg.1 hc_pos.le).eq_or_lt.resolve_right fun hlt ↦
        hno g hg (inf_comm g c ▸ hlt)).symm
    exact hc_pos.ne' (disjoint_self_iff.mp
      ((bandSpan_le_iff (isBand_disjointComplementSubmodule {c})).mpr hdisj hc_mem c
        (Set.mem_singleton c)))
  obtain ⟨g, ⟨_, hgz⟩, hcg_pos⟩ := hex_g
  have hcg_mem : c ⊓ g ∈ (sSup S).val.carrier :=
    SupCompletion.mem_of_le_mem inf_le_right (SupCompletion.of_le_iff_mem.mp hgz)
  rw [val_sSup_of_nonempty hS, SupCompletion.carrier_sSup_of_nonempty (hS.image _)] at hcg_mem
  have hex_xs : ∃ x ∈ S, ∃ s ∈ x.val.carrier, ¬ ((c ⊓ g) ⊓ s ≤ 0) := by
    by_contra hle0; push Not at hle0
    exact hcg_pos.not_ge (mem_supClosure_iff.mp hcg_mem 0 fun s hs ↦ by
      obtain ⟨_, ⟨x, hx, rfl⟩, hsx⟩ := Set.mem_iUnion₂.mp hs; exact hle0 x hx s hsx)
  obtain ⟨x, hx, s, hs, hns⟩ := hex_xs
  set t' := ((c ⊓ g) ⊓ s)⁺
  have ht'_pos : 0 < t' :=
    lt_of_le_of_ne (posPart_nonneg _) fun h0 ↦ hns (posPart_eq_zero.mp h0.symm)
  have ht'_le_c : t' ≤ c := sup_le (inf_le_left.trans inf_le_left) hc_pos.le
  have ht'_mem_x : t' ∈ x.val.carrier := SupCompletion.sup_mem_carrier
    (x.val.mem_of_le_mem inf_le_right hs) (SupCompletion.nonneg_iff_zero_mem.mp x.nonneg)
  let Pt' := bandProj (principalBand t')
    (isProjectionBand_of_conditionallyCompleteLattice (isBand_principalBand t'))
  have hPt'_neg : Pt' ((w - v)⁻) = 0 := (bandProj_eq_zero_iff _).mpr fun y hy ↦ by
    have hdisj : Disjoint t' (w - v)⁻ := disjoint_of_abs_le_left
      (by rw [abs_of_nonneg ht'_pos.le, abs_of_nonneg hc_pos.le]; exact ht'_le_c)
      (disjoint_posPart_negPart (w - v))
    have hle := (principalBand_le_iff (isBand_disjointComplementSubmodule {(w - v)⁻})).mpr
      fun _ hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hdisj
    exact (hle hy (w - v)⁻ (Set.mem_singleton _)).symm
  have hPt'_c : Pt' c = Pt' w - Pt' v := by
    have hmap := congrArg Pt' (posPart_sub_negPart (w - v)).symm
    rw [map_sub, map_sub, hPt'_neg, sub_zero] at hmap; exact hmap.symm
  let Gx : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ x.val }
  have hPt'_u : Pt' u = Pt' (supBandProj x u) := (bandProj_comp_eq_of_le _ _
    ((principalBand_le_iff (isBand_bandSpan Gx)).mpr (subset_bandSpan Gx
      ⟨ht'_pos.le, SupCompletion.of_le_iff_mem.mpr ht'_mem_x⟩)) u).symm
  exact lt_irrefl (0 : E) <| calc
    (0 : E) < t' := ht'_pos
    _ = Pt' t' := ((bandProj_eq_self_iff _).mpr (mem_principalBand_self t')).symm
    _ ≤ Pt' c := bandProj_mono _ _ ht'_le_c
    _ = Pt' w - Pt' v := hPt'_c
    _ ≤ Pt' u - Pt' v := sub_le_sub_right (bandProj_mono _ _ (supBandProj_le (sSup S) hu)) _
    _ ≤ Pt' v - Pt' v := sub_le_sub_right (hPt'_u ▸ bandProj_mono _ _ (hv ⟨x, hx, rfl⟩)) _
    _ = 0 := sub_self _

/-- `supBandProj` distributes over binary suprema on nonnegative elements. -/
theorem supBandProj_sup (x y : SupCompletionPos E) {u : E} (hu : 0 ≤ u) :
    supBandProj (x ⊔ y) u = supBandProj x u ⊔ supBandProj y u := by
  have h1 := supBandProj_sSup (S := {x, y}) (Set.insert_nonempty x {y}) hu
  rw [sSup_pair, Set.image_pair] at h1; exact h1.unique isLUB_pair

/-- `supBandProj (x + y) = supBandProj (x ⊔ y)` on `SupCompletionPos E`. -/
theorem supBandProj_add_eq_sup (x y : SupCompletionPos E) :
    supBandProj (x + y) = supBandProj (x ⊔ y) := by
  let Gxy : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ (x + y).val }
  let Gsup : Set E := { g : E | 0 ≤ g ∧ SupCompletion.of g ≤ (x ⊔ y).val }
  have hB : bandSpan Gxy = bandSpan Gsup := by
    refine le_antisymm ((bandSpan_le_iff (isBand_bandSpan Gsup)).mpr fun g ⟨hg0, hgxy⟩ ↦ ?_)
      ((bandSpan_le_iff (isBand_bandSpan Gxy)).mpr fun g ⟨hg0, hgsup⟩ ↦
        subset_bandSpan Gxy ⟨hg0, hgsup.trans (val_sup x y ▸
          sup_le (le_add_of_nonneg_right y.nonneg) (le_add_of_nonneg_left x.nonneg))⟩)
    let S := Set.image2 (· + ·) x.val.carrier y.val.carrier
    have hgS : g ∈ supClosure S := by
      have hg' := SupCompletion.of_le_iff_mem.mp (val_add x y ▸ hgxy)
      rwa [SupCompletion.carrier_add] at hg'
    have hlub : IsLUB ((fun s ↦ (g ⊓ s)⁺) '' S) g :=
      ⟨by rintro _ ⟨s, _, rfl⟩; exact sup_le inf_le_left hg0,
        fun u hu ↦ mem_supClosure_iff.mp hgS u fun s hs ↦
          le_trans (le_posPart (g ⊓ s)) (hu ⟨s, hs, rfl⟩)⟩
    refine (isBand_bandSpan Gsup).lub_mem ?_ hlub
    rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    have ha_mem : a⁺ ∈ bandSpan Gsup := subset_bandSpan Gsup ⟨posPart_nonneg a,
      SupCompletion.of_le_iff_mem.mpr ((SupCompletion.le_iff_carrier_subset.mp
        (le_sup_left : x.val ≤ x.val ⊔ y.val))
        (SupCompletion.sup_mem_carrier ha (SupCompletion.nonneg_iff_zero_mem.mp x.nonneg)))⟩
    have hb_mem : b⁺ ∈ bandSpan Gsup := subset_bandSpan Gsup ⟨posPart_nonneg b,
      SupCompletion.of_le_iff_mem.mpr ((SupCompletion.le_iff_carrier_subset.mp
        (le_sup_right : y.val ≤ x.val ⊔ y.val))
        (SupCompletion.sup_mem_carrier hb (SupCompletion.nonneg_iff_zero_mem.mp y.nonneg)))⟩
    have hle : (g ⊓ (a + b))⁺ ≤ a⁺ + b⁺ := sup_le
      (inf_le_right.trans (add_le_add (le_posPart a) (le_posPart b)))
      (add_nonneg (posPart_nonneg a) (posPart_nonneg b))
    exact (isBand_bandSpan Gsup).isOrderIdeal.mem_of_nonneg_of_le (posPart_nonneg _) hle
      ((bandSpan Gsup).add_mem ha_mem hb_mem)
  rw [supBandProj_def, bandProj_eq_of_band_eq _
    (isProjectionBand_of_conditionallyCompleteLattice (isBand_bandSpan Gsup)) hB, ← supBandProj_def]

/-- Subadditivity of `supBandProj` on nonnegative vectors. -/
theorem supBandProj_add_le (x y : SupCompletionPos E) {u : E} (hu : 0 ≤ u) :
    supBandProj (x + y) u ≤ supBandProj x u + supBandProj y u := by
  rw [supBandProj_add_eq_sup, supBandProj_sup x y hu]
  exact sup_le (le_add_of_nonneg_right (supBandProj_nonneg y hu))
    (le_add_of_nonneg_left (supBandProj_nonneg x hu))

/-- **Chebyshev inequality** in the Donner sup-completion. -/
theorem supBandProj_chebyshev (x : SupCompletionPos E) {e : E} (he : 0 ≤ e) {r : ℝ}
    (hr : 0 ≤ r) :
    SupCompletion.of (r • supBandProj
      (SupCompletion.posPart (x.val + SupCompletion.of (-r • e))) e) ≤ x.val := by
  let D : Set E := { a : E | a ∈ x.val.carrier ∧ 0 ≤ a }
  let S : Set (SupCompletionPos E) := { z : SupCompletionPos E |
    ∃ a ∈ D, z = ofPos (a - r • e)⁺ (posPart_nonneg _) }
  have hSne : S.Nonempty := ⟨ofPos (0 - r • e)⁺ (posPart_nonneg _),
    0, ⟨SupCompletion.nonneg_iff_zero_mem.mp x.nonneg, le_rfl⟩, rfl⟩
  let y := SupCompletion.posPart (x.val + SupCompletion.of (-r • e))
  have hy_eq : y = sSup S := by
    refine le_antisymm ?_ (sSup_le ?_)
    · rw [le_iff_val_le, SupCompletion.val_posPart]
      refine sup_le ?_ (sSup S).nonneg
      rw [SupCompletion.le_iff_carrier_subset, SupCompletion.carrier_add,
        SupCompletion.carrier_of]
      have hsub : Set.image2 (· + ·) x.val.carrier (Set.Iic (-r • e)) ⊆ (sSup S).val.carrier := by
        rintro _ ⟨b, hb, t, ht, rfl⟩
        have hbt : b + t ≤ (b⁺ - r • e)⁺ :=
          (add_le_add (le_posPart b) ht).trans
            (by rw [neg_smul, ← sub_eq_add_neg]; exact le_posPart _)
        have hsle : ofPos (b⁺ - r • e)⁺ (posPart_nonneg _) ≤ sSup S := le_sSup ⟨b⁺,
          ⟨SupCompletion.sup_mem_carrier hb (SupCompletion.nonneg_iff_zero_mem.mp x.nonneg),
            posPart_nonneg b⟩, rfl⟩
        rw [le_iff_val_le, val_ofPos] at hsle
        exact (sSup S).val.mem_of_le_mem hbt (SupCompletion.of_le_iff_mem.mp hsle)
      exact (supClosure_mono hsub).trans_eq (sSup S).val.closed
    · rintro _ ⟨a, ⟨ha, _⟩, rfl⟩
      rw [le_iff_val_le, val_ofPos, SupCompletion.val_posPart,
        ← val_ofPos (a - r • e)⁺ (posPart_nonneg _), ← SupCompletion.posPart_of,
        SupCompletion.val_posPart]
      refine sup_le ?_ le_sup_right
      rw [sub_eq_add_neg, ← neg_smul, SupCompletion.of_add]
      exact (add_le_add (SupCompletion.of_le_iff_mem.mpr ha) le_rfl).trans le_sup_left
  have hclaim : ∀ a ∈ D, r • supBandProj (ofPos (a - r • e)⁺ (posPart_nonneg _)) e ≤ a := by
    rintro a ⟨_, ha0⟩; set p := (a - r • e)⁺
    let P := bandProj (principalBand p)
      (isProjectionBand_of_conditionallyCompleteLattice (isBand_principalBand p))
    rw [supBandProj_ofPos (posPart_nonneg _)]; change r • P e ≤ a
    have hP_neg : P ((a - r • e)⁻) = 0 := (bandProj_eq_zero_iff _).mpr fun z hz ↦ by
      have hle := (principalBand_le_iff (isBand_disjointComplementSubmodule {(a - r • e)⁻})).mpr
        fun _ hzt ↦ by rw [Set.mem_singleton_iff.mp hzt]; exact disjoint_posPart_negPart (a - r • e)
      exact (hle hz (a - r • e)⁻ (Set.mem_singleton _)).symm
    have hPe_le_Pa : P (r • e) ≤ P a := by
      have hdiff : r • e - a = (a - r • e)⁻ - p := calc
        r • e - a = -(a - r • e) := by abel
        _ = -(p - (a - r • e)⁻) := by rw [posPart_sub_negPart]
        _ = (a - r • e)⁻ - p := by abel
      have hmap := congrArg P hdiff
      rw [map_sub, map_sub, hP_neg, zero_sub] at hmap
      exact sub_nonpos.mp (hmap.symm ▸ neg_nonpos.mpr (bandProj_nonneg _ _ (posPart_nonneg _)))
    exact (map_smul P r e).symm.trans_le (hPe_le_Pa.trans (bandProj_le _ _ ha0))
  refine SupCompletion.of_le_iff_mem.mpr (x.val.lub_mem_carrier ?_
    (isLUB_image_smul_of_nonneg hr (hSne.image _) (hy_eq ▸ supBandProj_sSup hSne he)))
  rintro _ ⟨_, ⟨_, ⟨a, haD, rfl⟩, rfl⟩, rfl⟩
  exact x.val.mem_of_le_mem (hclaim a haD) haD.1

end SupBandProj

/-! ### Section 3: Non-Vacuity and Separation Witnesses on `ℝ` and `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness: `⊤` in `SupCompletionPos ℝ` is strictly above every `ofPos g hg`. -/
theorem supCompletionPos_top_ne_ofPos_real (g : ℝ) (hg : 0 ≤ g) :
    (⊤ : SupCompletionPos ℝ) ≠ SupCompletionPos.ofPos g hg := fun h ↦ by
  have hmem : g + 1 ∈ (⊤ : SupCompletionPos ℝ).val.carrier := by simp
  rw [h, SupCompletionPos.val_ofPos, SupCompletion.carrier_of, Set.mem_Iic] at hmem; linarith

/-- Separation witness: `⊤ : SupCompletion ℝ` has no additive inverse. -/
theorem not_isUnit_top_real : ¬ ∃ y : SupCompletion ℝ, (⊤ : SupCompletion ℝ) + y = 0 := fun hy ↦ by
  obtain ⟨g, hg⟩ := SupCompletion.isUnit_iff_mem_range_of.mp hy
  have hmem : g + 1 ∈ (⊤ : SupCompletion ℝ).carrier := by simp
  rw [hg, SupCompletion.carrier_of, Set.mem_Iic] at hmem; linarith

/-- Jordan decomposition witness on `ℝ`: `abs (of (-2)) = ofPos 2 _`. -/
theorem abs_of_neg_two_real :
    SupCompletion.abs (SupCompletion.of (-2 : ℝ)) =
      SupCompletionPos.ofPos (2 : ℝ) (by norm_num) := by
  rw [SupCompletion.abs_of]; congr 1; norm_num

/-- Positive witness: `extendSupPos (2 • LinearMap.id)` doubles `ofPos 3` and fixes `⊤`. -/
theorem extendSupPos_two_smul_id_real :
    let T : ℝ →ₗ[ℝ] ℝ := (2 : ℝ) • LinearMap.id
    SupCompletionPos.extendSupPos T (SupCompletionPos.ofPos (3 : ℝ) (by norm_num)) =
        SupCompletionPos.ofPos (6 : ℝ) (by norm_num) ∧
      SupCompletionPos.extendSupPos T (⊤ : SupCompletionPos ℝ) = ⊤ := by
  intro T
  have hTpos : ∀ g : ℝ, 0 ≤ g → 0 ≤ T g := fun g hg ↦ mul_nonneg (by norm_num) hg
  refine ⟨by
    rw [SupCompletionPos.extendSupPos_ofPos hTpos (by norm_num)]
    congr 1; simp [T]; norm_num, le_antisymm le_top (SupCompletionPos.le_iff_val_le.mpr ?_)⟩
  rw [SupCompletion.le_iff_carrier_subset, SupCompletionPos.val_top, SupCompletion.carrier_top]
  intro r _
  have hle : SupCompletionPos.ofPos (T (max r 0 / 2))⁺ (posPart_nonneg _) ≤
      SupCompletionPos.extendSupPos T (⊤ : SupCompletionPos ℝ) :=
    le_sSup ⟨max r 0 / 2, div_nonneg (le_max_right r 0) (by norm_num), le_top, rfl⟩
  have hT : T (max r 0 / 2) = max r 0 := by simp [T]; ring
  have hEqPos : SupCompletionPos.ofPos (T (max r 0 / 2))⁺ (posPart_nonneg _) =
      SupCompletionPos.ofPos (max r 0) (le_max_right r 0) := by
    apply SupCompletionPos.ext; simp [hT]
  rw [hEqPos] at hle
  rw [SupCompletionPos.le_iff_val_le, SupCompletionPos.val_ofPos] at hle
  exact (SupCompletionPos.extendSupPos T ⊤).val.mem_of_le_mem (le_max_left r 0)
    (SupCompletion.of_le_iff_mem.mp hle)

/-- Positive witness: `supBandProj (ofPos 1) = LinearMap.id` on `ℝ`. -/
theorem supBandProj_pos_real :
    supBandProj (SupCompletionPos.ofPos (1 : ℝ) zero_le_one) = LinearMap.id := by
  rw [supBandProj_ofPos zero_le_one]
  have hB : principalBand (1 : ℝ) = ⊤ := le_antisymm le_top fun r _ ↦
    (isBand_principalBand (1 : ℝ)).isOrderIdeal (show |r| ≤ |(|r| + 1) • (1 : ℝ)| by
      simp [abs_of_nonneg (by linarith [abs_nonneg r] : 0 ≤ |r| + 1)])
      (Submodule.smul_mem _ _ (mem_principalBand_self (1 : ℝ)))
  apply LinearMap.ext; intro x
  rw [bandProj_eq_of_band_eq _ isProjectionBand_top hB,
    (bandProj_eq_self_iff isProjectionBand_top).mpr trivial, LinearMap.id_apply]

/-- Positive witness on `Fin 2 → ℝ`: the sup of the two basis embeddings is the constant `1`. -/
theorem supCompletionPos_sup_basis_fin_two_real :
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    SupCompletionPos.ofPos e₀ (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num) ⊔
        SupCompletionPos.ofPos e₁ (fun i ↦ by dsimp [e₁]; split_ifs <;> norm_num) =
      SupCompletionPos.ofPos (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one) := by
  intro e₀ e₁; ext w
  simp only [SupCompletionPos.val_sup, SupCompletionPos.val_ofPos, ← SupCompletion.of_sup]
  have heq : e₀ ⊔ e₁ = fun _ : Fin 2 ↦ (1 : ℝ) := by ext i; fin_cases i <;> simp [e₀, e₁]
  rw [heq]

/-- Positive witness on `Fin 2 → ℝ`: coordinate swap is order-continuous and swaps basis
embeddings while fixing `⊤`. -/
theorem extendSupPos_swap_fin_two_real :
    let S : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun f i ↦ if i = 0 then f 1 else f 0
        map_add' := fun f g ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r f ↦ by ext i; fin_cases i <;> simp }
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    IsOrderContinuous S ∧
      SupCompletionPos.extendSupPos S
          (SupCompletionPos.ofPos e₀ (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num)) =
        SupCompletionPos.ofPos e₁ (fun i ↦ by dsimp [e₁]; split_ifs <;> norm_num) ∧
      SupCompletionPos.extendSupPos S (⊤ : SupCompletionPos (Fin 2 → ℝ)) = ⊤ := by
  intro S e₀ e₁
  have hSpos : ∀ g : Fin 2 → ℝ, 0 ≤ g → 0 ≤ S g := fun g hg i ↦ by
    dsimp [S]; split_ifs <;> exact hg _
  let e : (Fin 2 → ℝ) ≃o (Fin 2 → ℝ) :=
    { toFun := S, invFun := S, left_inv := fun f ↦ by ext i; fin_cases i <;> rfl,
      right_inv := fun f ↦ by ext i; fin_cases i <;> rfl,
      map_rel_iff' := fun {f g} ↦ ⟨fun h i ↦ by fin_cases i <;> [exact h 1; exact h 0],
        fun h i ↦ by dsimp [S]; split_ifs <;> exact h _⟩ }
  have hScont : IsOrderContinuous S := by
    intro Γ _ _ _ x a ⟨D, ⟨d₀, hd₀⟩, hDdir, hDglb, hbound⟩
    refine ⟨S '' D, ⟨S d₀, d₀, hd₀, rfl⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨d₁, hd₁, rfl⟩ _ ⟨d₂, hd₂, rfl⟩
      obtain ⟨d₃, hd₃, h₃₁, h₃₂⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨S d₃, ⟨d₃, hd₃, rfl⟩, e.monotone h₃₁, e.monotone h₃₂⟩
    · exact e.isGLB_image.mpr ((show e.symm 0 = 0 from map_zero S).symm ▸ hDglb)
    · rintro _ ⟨d, hd, rfl⟩; obtain ⟨α₀, hα₀⟩ := hbound d hd
      refine ⟨α₀, fun α hα i ↦ ?_⟩
      have habs : |S (x α) - S a| = S |x α - a| := by ext j; fin_cases j <;> simp [S]
      rw [Function.comp_apply, habs]; exact e.monotone (hα₀ α hα) i
  refine ⟨hScont, ?_, le_antisymm le_top (SupCompletionPos.le_iff_val_le.mpr ?_)⟩
  · rw [SupCompletionPos.extendSupPos_ofPos hSpos]; congr 1; ext i; fin_cases i <;> simp [S, e₀, e₁]
  · rw [SupCompletion.le_iff_carrier_subset, SupCompletionPos.val_top, SupCompletion.carrier_top]
    intro r _
    let g : Fin 2 → ℝ := fun i ↦ max (S r i) 0
    have hle : SupCompletionPos.ofPos (S g)⁺ (posPart_nonneg _) ≤
        SupCompletionPos.extendSupPos S (⊤ : SupCompletionPos (Fin 2 → ℝ)) :=
      le_sSup ⟨g, fun i ↦ le_max_right _ _, le_top, rfl⟩
    have hEq : S g = fun i ↦ max (r i) 0 := by ext i; fin_cases i <;> simp [S, g]
    have hnonneg : (0 : Fin 2 → ℝ) ≤ fun i ↦ max (r i) 0 := fun i ↦ le_max_right (r i) 0
    have hEqPos : SupCompletionPos.ofPos (S g)⁺ (posPart_nonneg _) =
        SupCompletionPos.ofPos (fun i ↦ max (r i) 0) hnonneg := by
      apply SupCompletionPos.ext
      rw [SupCompletionPos.val_ofPos, SupCompletionPos.val_ofPos, hEq,
        posPart_eq_self.mpr hnonneg]
    rw [hEqPos] at hle
    rw [SupCompletionPos.le_iff_val_le, SupCompletionPos.val_ofPos] at hle
    exact (SupCompletionPos.extendSupPos S ⊤).val.mem_of_le_mem (fun i ↦ le_max_left (r i) 0)
      (SupCompletion.of_le_iff_mem.mp hle)

/-- Positive witness on `Fin 2 → ℝ`: `supBandProj (ofPos e₀)` projects `(1, 1)` to `e₀` and
annihilates `e₁`. -/
theorem supBandProj_basis_fin_two_real :
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    supBandProj (SupCompletionPos.ofPos e₀ (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num))
        (fun _ ↦ (1 : ℝ)) = e₀ ∧
      supBandProj (SupCompletionPos.ofPos e₀ (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num))
        e₁ = 0 := by
  intro e₀ e₁
  have he₀ : 0 ≤ e₀ := fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num
  have he₁ : 0 ≤ e₁ := fun i ↦ by dsimp [e₁]; split_ifs <;> norm_num
  have hdisj : Disjoint e₀ e₁ := by
    rw [disjoint_iff_of_nonneg he₀ he₁]; ext i; fin_cases i <;> simp [e₀, e₁]
  have hPe₁ : supBandProj (SupCompletionPos.ofPos e₀ he₀) e₁ = 0 := by
    rw [supBandProj_ofPos he₀]; refine (bandProj_eq_zero_iff _).mpr fun z hz ↦ ?_
    have hle := (principalBand_le_iff (isBand_disjointComplementSubmodule {e₁})).mpr
      fun _ hzt ↦ by rw [Set.mem_singleton_iff.mp hzt]; exact hdisj
    exact (hle hz e₁ (Set.mem_singleton e₁)).symm
  have hPe₀ : supBandProj (SupCompletionPos.ofPos e₀ he₀) e₀ = e₀ := by
    rw [supBandProj_ofPos he₀]; exact (bandProj_eq_self_iff _).mpr (mem_principalBand_self e₀)
  have h1 : (fun _ : Fin 2 ↦ (1 : ℝ)) = e₀ + e₁ := by ext i; fin_cases i <;> simp [e₀, e₁]
  exact ⟨by rw [h1, map_add, hPe₀, hPe₁, add_zero], hPe₁⟩

/-- Separation witness on `Fin 2 → ℝ`: `supBandProj` is positively scale-invariant while
distinguishing orthogonal basis projections. -/
theorem supBandProj_smul_ne_fin_two_real :
    let e₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let e₁ : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
    supBandProj ((2 : ℝ≥0) • SupCompletionPos.ofPos e₀
          (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num)) =
        supBandProj (SupCompletionPos.ofPos e₀ (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num)) ∧
      supBandProj (SupCompletionPos.ofPos e₀ (fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num)) ≠
        supBandProj (SupCompletionPos.ofPos e₁
          (fun i ↦ by dsimp [e₁]; split_ifs <;> norm_num)) := by
  intro e₀ e₁
  have he₀ : 0 ≤ e₀ := fun i ↦ by dsimp [e₀]; split_ifs <;> norm_num
  have he₁ : 0 ≤ e₁ := fun i ↦ by dsimp [e₁]; split_ifs <;> norm_num
  refine ⟨supBandProj_smul_of_pos (by norm_num) _, fun heq ↦ ?_⟩
  have h0 : supBandProj (SupCompletionPos.ofPos e₀ he₀) e₁ = 0 := supBandProj_basis_fin_two_real.2
  have h1 : supBandProj (SupCompletionPos.ofPos e₁ he₁) e₁ = e₁ := by
    rw [supBandProj_ofPos he₁]; exact (bandProj_eq_self_iff _).mpr (mem_principalBand_self e₁)
  have hcontra := congrFun (congrArg (fun T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) ↦ T e₁) heq) 1
  rw [h0, h1] at hcontra; norm_num [e₁] at hcontra

/-- Concrete Chebyshev witness on `Fin 2 → ℝ`. -/
theorem supBandProj_chebyshev_fin_two_real :
    let x := SupCompletionPos.ofPos (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 3)
      (fun i ↦ by fin_cases i <;> norm_num)
    let e : Fin 2 → ℝ := fun _ ↦ 1
    SupCompletion.of ((2 : ℝ) • supBandProj
      (SupCompletion.posPart (x.val + SupCompletion.of (-(2 : ℝ) • e))) e) ≤ x.val :=
  supBandProj_chebyshev _ (fun _ ↦ zero_le_one) (by norm_num)

end Witnesses
end VectorLattice
