module

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.ExteriorSubmodularity
public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.PolynomialGoodness

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Real

/-!
# Proof of the Dani–Margulis / Kleinbock–Margulis Quantitative Non-Divergence Theorem

Pure-proof under standard Lean axioms of the one-dimensional quantitative polynomial
non-divergence theorem on
`SL(n, ℝ) ⧸ SL(n, ℤ)` (`Dynamics.daniMargulis_nonDivergence`), assembling:

1. **Flag combinatorics** on proper nonzero primitive submodules of `ℤ^n`:
   - Every partial flag has cardinality at most `n - 1`.
   - When `Δ, Λ` are incompatible elements compatible with a flag `C`, both `Δ ⊓ Λ` and
     `satSubmodule (Δ ⊔ Λ)` lie in `{⊥, ⊤} ∪ C` or are compatible with `insert Δ C`.
2. **Inductive Kleinbock–Margulis quantitative covering** on `[u, w]` by backward induction on
   flag cardinality (`k = (n - 1) - C.card`):
   - At each step, maximal polynomial sublevel intervals `(a_t, b_t)` for `primCovol (h ·) Δ < ρ`
     form a finite open cover of the excursion set; our 1D finite interval covering lemma selects
     a subcover of total length at most `2 * (w - u)`.
   - On each selected interval `[a_t, b_t]`, `(C₀, α₀)`-goodness of `primCovol (h ·) Δ_t`,
     exterior covolume submodularity, and the induction hypothesis for `insert Δ_t C` at the
     geometric-mean threshold `√(ρ * δ)` yield the inductive measure bound.
3. **Reduction from `cosetMinkowskiSystole`**: any short nonzero vector in `h(t) ℤ^n` generates
   a rank-1 primitive submodule whose covolume is at most its norm.

## Main declarations

- `Dynamics.daniMargulis_nonDivergence_core`: proved under standard Lean axioms, quantitative
  non-divergence theorem stated
  in terms of `Dynamics.slFrameWedge`.
-/

public section

open Filter MeasureTheory Module Set Topology
open scoped ENNReal MatrixGroups Polynomial

namespace Dynamics

/-! ### 1. Partial flags of proper nonzero primitive submodules -/

section PrimitiveFlags

private def IsProperPrimitive {n : ℕ} (Δ : Submodule ℤ (Fin n → ℤ)) : Prop :=
  IsPrimitiveSubmodule Δ ∧ 1 ≤ Module.finrank ℤ Δ ∧ Module.finrank ℤ Δ ≤ n - 1

private def IsPrimitiveFlag {n : ℕ} (C : Finset (Submodule ℤ (Fin n → ℤ))) : Prop :=
  (∀ Δ ∈ C, IsProperPrimitive Δ) ∧
  (∀ Δ₁ ∈ C, ∀ Δ₂ ∈ C, Δ₁ ≤ Δ₂ ∨ Δ₂ ≤ Δ₁)

private def IsCompatWith {n : ℕ} (C : Finset (Submodule ℤ (Fin n → ℤ)))
    (Δ : Submodule ℤ (Fin n → ℤ)) : Prop :=
  IsProperPrimitive Δ ∧ Δ ∉ C ∧ ∀ Γ ∈ C, Δ ≤ Γ ∨ Γ ≤ Δ

private lemma card_flag_le {n : ℕ} {C : Finset (Submodule ℤ (Fin n → ℤ))}
    (hC : IsPrimitiveFlag C) : C.card ≤ n - 1 := by
  classical
  have hinj : Set.InjOn (fun Δ : Submodule ℤ (Fin n → ℤ) ↦ Module.finrank ℤ Δ) (C : Set _) := by
    intro Δ₁ h₁ Δ₂ h₂ heq
    dsimp only at heq
    by_contra hne
    rcases hC.2 Δ₁ h₁ Δ₂ h₂ with hle | hle
    · have := finrank_lt_of_lt_isPrimitive (lt_of_le_of_ne hle hne) (hC.1 Δ₁ h₁).1
      omega
    · have := finrank_lt_of_lt_isPrimitive (lt_of_le_of_ne hle (Ne.symm hne)) (hC.1 Δ₂ h₂).1
      omega
  have hsub : C.image (fun Δ : Submodule ℤ (Fin n → ℤ) ↦ Module.finrank ℤ Δ) ⊆
      Finset.Icc 1 (n - 1) := by
    intro k hk
    obtain ⟨Δ, hΔ, rfl⟩ := Finset.mem_image.mp hk
    exact Finset.mem_Icc.mpr ⟨(hC.1 Δ hΔ).2.1, (hC.1 Δ hΔ).2.2⟩
  calc C.card = (C.image (fun Δ : Submodule ℤ (Fin n → ℤ) ↦ Module.finrank ℤ Δ)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card hsub
    _ = n - 1 := by simp

private lemma isPrimitiveFlag_insert {n : ℕ} {C : Finset (Submodule ℤ (Fin n → ℤ))}
    {Δ : Submodule ℤ (Fin n → ℤ)} [DecidableEq (Submodule ℤ (Fin n → ℤ))]
    (hC : IsPrimitiveFlag C) (hΔ : IsCompatWith C Δ) :
    IsPrimitiveFlag (insert Δ C) ∧ (insert Δ C).card = C.card + 1 := by
  refine ⟨⟨?_, ?_⟩, Finset.card_insert_of_notMem hΔ.2.1⟩
  · intro Γ hΓ
    rcases Finset.mem_insert.mp hΓ with rfl | hΓC
    · exact hΔ.1
    · exact hC.1 Γ hΓC
  · intro Γ₁ h₁ Γ₂ h₂
    rcases Finset.mem_insert.mp h₁ with rfl | h₁C <;>
    rcases Finset.mem_insert.mp h₂ with rfl | h₂C
    · exact Or.inl le_rfl
    · exact hΔ.2.2 Γ₂ h₂C
    · exact (hΔ.2.2 Γ₁ h₁C).symm
    · exact hC.2 Γ₁ h₁C Γ₂ h₂C

private lemma not_compat_of_card_eq {n : ℕ} {C : Finset (Submodule ℤ (Fin n → ℤ))}
    (hC : IsPrimitiveFlag C) (hcard : C.card = n - 1) (Δ : Submodule ℤ (Fin n → ℤ)) :
    ¬ IsCompatWith C Δ := by
  classical
  intro hΔ
  obtain ⟨hflag, hcard'⟩ := isPrimitiveFlag_insert hC hΔ
  have hle := card_flag_le hflag
  omega

private lemma compat_inf_cases {n : ℕ} {C : Finset (Submodule ℤ (Fin n → ℤ))}
    {Δ Λ : Submodule ℤ (Fin n → ℤ)} [DecidableEq (Submodule ℤ (Fin n → ℤ))]
    (hΔ : IsCompatWith C Δ) (hΛ : IsCompatWith C Λ) (hincomp : ¬ (Δ ≤ Λ ∨ Λ ≤ Δ)) :
    Δ ⊓ Λ = ⊥ ∨ Δ ⊓ Λ ∈ C ∨ IsCompatWith (insert Δ C) (Δ ⊓ Λ) := by
  by_cases hbot : Δ ⊓ Λ = ⊥
  · exact Or.inl hbot
  right
  by_cases hmem : Δ ⊓ Λ ∈ C
  · exact Or.inl hmem
  right
  have hprim : IsPrimitiveSubmodule (Δ ⊓ Λ) := isPrimitiveSubmodule_inf hΔ.1.1 hΛ.1.1
  have hlt : Δ ⊓ Λ < Δ := lt_of_le_of_ne inf_le_left fun heq ↦
    hincomp (Or.inl (heq ▸ inf_le_right))
  have hrk_pos : 1 ≤ Module.finrank ℤ ↥(Δ ⊓ Λ) := by
    have hne0 : Module.finrank ℤ ↥(Δ ⊓ Λ) ≠ 0 := mt finrank_eq_zero_iff_bot.mp hbot
    omega
  have hrk_le : Module.finrank ℤ ↥(Δ ⊓ Λ) ≤ n - 1 :=
    (finrank_lt_of_lt_isPrimitive hlt hprim).le.trans hΔ.1.2.2
  refine ⟨⟨hprim, hrk_pos, hrk_le⟩, ?_, ?_⟩
  · intro hins
    rcases Finset.mem_insert.mp hins with heq | hC
    · exact hlt.ne heq
    · exact hmem hC
  · intro Γ hΓ
    rcases Finset.mem_insert.mp hΓ with rfl | hΓC
    · exact Or.inl inf_le_left
    · rcases hΔ.2.2 Γ hΓC with hΔΓ | hΓΔ
      · exact Or.inl (inf_le_left.trans hΔΓ)
      · rcases hΛ.2.2 Γ hΓC with hΛΓ | hΓΛ
        · exact absurd (hΛΓ.trans hΓΔ) (fun h ↦ hincomp (Or.inr h))
        · exact Or.inr (le_inf hΓΔ hΓΛ)

private lemma compat_sup_cases {n : ℕ} {C : Finset (Submodule ℤ (Fin n → ℤ))}
    {Δ Λ : Submodule ℤ (Fin n → ℤ)} [DecidableEq (Submodule ℤ (Fin n → ℤ))]
    (hC : IsPrimitiveFlag C) (hΔ : IsCompatWith C Δ) (hΛ : IsCompatWith C Λ)
    (hincomp : ¬ (Δ ≤ Λ ∨ Λ ≤ Δ)) :
    satSubmodule (Δ ⊔ Λ) = ⊤ ∨ satSubmodule (Δ ⊔ Λ) ∈ C ∨
      IsCompatWith (insert Δ C) (satSubmodule (Δ ⊔ Λ)) := by
  let S := satSubmodule (Δ ⊔ Λ)
  by_cases htop : S = ⊤
  · exact Or.inl htop
  right
  by_cases hmem : S ∈ C
  · exact Or.inl hmem
  right
  have hprim : IsPrimitiveSubmodule S := isPrimitiveSubmodule_satSubmodule _
  have hΔle : Δ ≤ S := le_sup_left.trans (le_satSubmodule _)
  have hlt : Δ < S := lt_of_le_of_ne hΔle fun heq ↦
    hincomp (Or.inr ((le_sup_right.trans (le_satSubmodule _)).trans heq.symm.le))
  have hrk_pos : 1 ≤ Module.finrank ℤ S :=
    hΔ.1.2.1.trans (finrank_lt_of_lt_isPrimitive hlt hΔ.1.1).le
  have hrk_le : Module.finrank ℤ S ≤ n - 1 := by
    have hle_n : Module.finrank ℤ S ≤ n := finrank_le_of_intSubmodule S
    have hne_n : Module.finrank ℤ S ≠ n := mt (finrank_eq_n_iff_top hprim).mp htop
    omega
  refine ⟨⟨hprim, hrk_pos, hrk_le⟩, ?_, ?_⟩
  · intro hins
    rcases Finset.mem_insert.mp hins with heq | hCmem
    · exact hlt.ne' heq
    · exact hmem hCmem
  · intro Γ hΓ
    rcases Finset.mem_insert.mp hΓ with rfl | hΓC
    · exact Or.inr hΔle
    · rcases hΔ.2.2 Γ hΓC with hΔΓ | hΓΔ
      · rcases hΛ.2.2 Γ hΓC with hΛΓ | hΓΛ
        · exact Or.inl ((satSubmodule_le_iff (hC.1 Γ hΓC).1).mpr (sup_le hΔΓ hΛΓ))
        · exact absurd (hΔΓ.trans hΓΛ) (fun h ↦ hincomp (Or.inl h))
      · exact Or.inr (hΓΔ.trans hΔle)

end PrimitiveFlags

/-! ### 2. Threshold algebra and inductive Kleinbock–Margulis covering -/

section InductiveCovering

private noncomputable def kmConst (C₀ : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * (C₀ + kmConst C₀ k)

private lemma kmConst_nonneg {C₀ : ℝ} (hC₀ : 0 ≤ C₀) : ∀ k : ℕ, 0 ≤ kmConst C₀ k
  | 0 => le_rfl
  | k + 1 => by dsimp only [kmConst]; linarith [kmConst_nonneg hC₀ k]

private lemma kmConst_pos {C₀ : ℝ} (hC₀ : 0 < C₀) {k : ℕ} (hk : 1 ≤ k) : 0 < kmConst C₀ k := by
  cases k with
  | zero => omega
  | succ m =>
    dsimp only [kmConst]
    linarith [kmConst_nonneg hC₀.le m]

private noncomputable def kmThresh (ρ : ℝ) (k : ℕ) (δ : ℝ) : ℝ :=
  ρ * (δ / ρ) ^ ((1 : ℝ) / (2 : ℝ) ^ k)

private lemma kmThresh_succ {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ) (k : ℕ) :
    kmThresh ρ (k + 1) δ = kmThresh ρ k (Real.sqrt (ρ * δ)) := by
  dsimp only [kmThresh]
  congr 1
  have hsqrt : Real.sqrt (ρ * δ) / ρ = (δ / ρ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    have h1 : Real.sqrt (ρ * δ) / ρ = Real.sqrt (ρ * δ) / Real.sqrt (ρ ^ 2) := by
      rw [Real.sqrt_sq hρ.le]
    rw [h1, ← Real.sqrt_div (by positivity)]
    congr 1; field_simp [hρ.ne']
  rw [hsqrt, ← Real.rpow_mul (by positivity)]
  congr 1
  rw [pow_succ]; ring

private lemma kmThresh_bounds {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδρ : δ ≤ ρ) (k : ℕ) :
    δ ≤ Real.sqrt (ρ * δ) ∧ Real.sqrt (ρ * δ) ≤ kmThresh ρ (k + 1) δ ∧
      kmThresh ρ (k + 1) δ ≤ ρ := by
  have hq_pos : 0 < δ / ρ := div_pos hδ0 hρ
  have hq_le1 : δ / ρ ≤ 1 := (div_le_one hρ).mpr hδρ
  have hsq1 : δ ≤ Real.sqrt (ρ * δ) := by
    rw [Real.le_sqrt hδ0.le (by positivity)]; nlinarith
  have hexp_le : (1 : ℝ) / (2 : ℝ) ^ (k + 1) ≤ (1 : ℝ) / 2 := by
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      rw [pow_succ]; have : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      linarith
    exact one_div_le_one_div_of_le (by norm_num) h2le
  have hrpow1 : (δ / ρ) ^ ((1 : ℝ) / 2) ≤ (δ / ρ) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) :=
    Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le1 hexp_le
  have hrpow2 : (δ / ρ) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ 1 :=
    Real.rpow_le_one hq_pos.le hq_le1 (by positivity)
  have hsqrt_eq : Real.sqrt (ρ * δ) = ρ * (δ / ρ) ^ ((1 : ℝ) / 2) := by
    have h1 : Real.sqrt (ρ * δ) / ρ = (δ / ρ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      have : Real.sqrt (ρ * δ) / ρ = Real.sqrt (ρ * δ) / Real.sqrt (ρ ^ 2) := by
        rw [Real.sqrt_sq hρ.le]
      rw [this, ← Real.sqrt_div (by positivity)]; congr 1; field_simp [hρ.ne']
    exact ((div_eq_iff hρ.ne').mp h1).trans (mul_comm _ _)
  refine ⟨hsq1, ?_, ?_⟩
  · dsimp only [kmThresh]; rw [hsqrt_eq]; exact mul_le_mul_of_nonneg_left hrpow1 hρ.le
  · dsimp only [kmThresh]; calc ρ * (δ / ρ) ^ ((1 : ℝ) / (2 : ℝ) ^ (k + 1)) ≤ ρ * 1 :=
        mul_le_mul_of_nonneg_left hrpow2 hρ.le
      _ = ρ := mul_one ρ

private lemma km_inductive_covering {n d : ℕ} (hn : 2 ≤ n) (hd : 1 ≤ d)
    {h : ℝ → SL(n, ℝ)} (hh : IsPolynomialSLMap d h) {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    let D : ℕ := 2 * (n - 1) * d
    let C₀ : ℝ := ((D : ℝ) + 1) * (2 * (D : ℝ) + 1)
    let α₀ : ℝ := (2 : ℝ) / (D : ℝ)
    ∀ (k : ℕ) (u w : ℝ), u < w →
      ∀ (C : Finset (Submodule ℤ (Fin n → ℤ))),
        IsPrimitiveFlag C → (n - 1) - C.card = k →
        (∀ Γ ∈ C, ∀ t ∈ Icc u w, primCovol (h t) Γ ≤ ρ) →
        (∀ Δ, IsCompatWith C Δ → ρ ≤ sSup ((fun t ↦ primCovol (h t) Δ) '' Icc u w)) →
        ∀ δ ∈ Ioc (0 : ℝ) ρ,
          volume.real {t : ℝ | t ∈ Icc u w ∧
            (∀ Γ ∈ C, kmThresh ρ k δ ≤ primCovol (h t) Γ) ∧
            (∃ Δ, IsCompatWith C Δ ∧ primCovol (h t) Δ < δ)} ≤
            kmConst C₀ k * (kmThresh ρ k δ / ρ) ^ α₀ * (w - u) := by
  classical
  intro D C₀ α₀ k
  have hD : 1 ≤ D := by
    dsimp only [D]
    have hnm : 1 ≤ n - 1 := by omega
    nlinarith
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hα₀_pos : 0 < α₀ := by dsimp only [α₀, D]; positivity
  induction k with
  | zero =>
    intro u w huw C hC hcard _ _ δ _
    have hcard_eq : C.card = n - 1 := by have := card_flag_le hC; omega
    have hemp : {t : ℝ | t ∈ Icc u w ∧
        (∀ Γ ∈ C, kmThresh ρ 0 δ ≤ primCovol (h t) Γ) ∧
        (∃ Δ, IsCompatWith C Δ ∧ primCovol (h t) Δ < δ)} = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, Δ, hΔ, _⟩ ↦
        not_compat_of_card_eq hC hcard_eq Δ hΔ
    rw [hemp, measureReal_empty, kmConst, zero_mul, zero_mul]
  | succ k ih =>
    intro u w huw C hC hcard hA1 hA2 δ hδ
    let δ' : ℝ := Real.sqrt (ρ * δ)
    let θ : ℝ := kmThresh ρ (k + 1) δ
    have hδ'_pos : 0 < δ' := Real.sqrt_pos.mpr (mul_pos hρ.1 hδ.1)
    have htb := kmThresh_bounds hρ.1 hδ.1 hδ.2 k
    have hδ_le_δ' : δ ≤ δ' := htb.1
    have hδ'_le_θ : δ' ≤ θ := htb.2.1
    have hθ_le_ρ : θ ≤ ρ := htb.2.2
    have hδ'_mem : δ' ∈ Ioc (0 : ℝ) ρ := ⟨hδ'_pos, hδ'_le_θ.trans hθ_le_ρ⟩
    have hθ_pos : 0 < θ := lt_of_lt_of_le hδ'_pos hδ'_le_θ
    have hθ_eq : θ = kmThresh ρ k δ' := kmThresh_succ hρ.1 hδ.1 k
    let E : Set ℝ := {t : ℝ | t ∈ Icc u w ∧
      (∀ Γ ∈ C, θ ≤ primCovol (h t) Γ) ∧
      (∃ Δ, IsCompatWith C Δ ∧ primCovol (h t) Δ < δ)}
    let U : Set ℝ := {t : ℝ | t ∈ Ioo u w ∧ ∃ Δ, IsCompatWith C Δ ∧ primCovol (h t) Δ < ρ}
    -- Finite set of compatible submodules attaining covolume ≤ ρ on [u, w]
    have hF_fin : {Δ : Submodule ℤ (Fin n → ℤ) |
        IsCompatWith C Δ ∧ ∃ t ∈ Icc u w, primCovol (h t) Δ ≤ ρ}.Finite :=
      (finite_primitive_primCovol_le hh u w ρ).subset fun Δ ⟨hΔ, ht⟩ ↦ ⟨hΔ.1.1, ht⟩
    let Ffin : Finset (Submodule ℤ (Fin n → ℤ)) := hF_fin.toFinset
    have hmem_Ffin {Δ : Submodule ℤ (Fin n → ℤ)} :
        Δ ∈ Ffin ↔ IsCompatWith C Δ ∧ ∃ t ∈ Icc u w, primCovol (h t) Δ ≤ ρ :=
      hF_fin.mem_toFinset
    -- Associate to each Δ ∈ Ffin a polynomial Q_Δ of degree ≤ D with (primCovol (h t) Δ)^2 = Q_Δ(t)
    have hpoly_all : ∀ Δ : Submodule ℤ (Fin n → ℤ),
        ∃ Q : ℝ[X], IsCompatWith C Δ →
          Q.natDegree ≤ D ∧ ∀ t : ℝ, (primCovol (h t) Δ) ^ 2 = Q.eval t := fun Δ ↦ by
      by_cases hΔ : IsCompatWith C Δ
      · obtain ⟨Q, hdeg, hev⟩ := exists_poly_primCovol_sq hh hΔ.1.2.2
        exact ⟨Q, fun _ ↦ ⟨hdeg, hev⟩⟩
      · exact ⟨0, fun h' ↦ absurd h' hΔ⟩
    choose Qof hQof using hpoly_all
    let Pof : Submodule ℤ (Fin n → ℤ) → ℝ[X] := fun Δ ↦ Qof Δ - Polynomial.C (ρ ^ 2)
    have hP_lt {Δ : Submodule ℤ (Fin n → ℤ)} (hΔ : IsCompatWith C Δ) (t : ℝ) :
        (Pof Δ).eval t < 0 ↔ primCovol (h t) Δ < ρ := by
      have hsq := (hQof Δ hΔ).2 t
      have hpos := primCovol_pos (h t) Δ
      simp only [Pof, Polynomial.eval_sub, Polynomial.eval_C, ← hsq, sub_lt_zero]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [hρ.1]⟩
    have hP_le {Δ : Submodule ℤ (Fin n → ℤ)} (hΔ : IsCompatWith C Δ) (t : ℝ) :
        (Pof Δ).eval t ≤ 0 ↔ primCovol (h t) Δ ≤ ρ := by
      have hsq := (hQof Δ hΔ).2 t
      have hpos := primCovol_pos (h t) Δ
      simp only [Pof, Polynomial.eval_sub, Polynomial.eval_C, ← hsq, sub_nonpos]
      exact ⟨fun h ↦ by nlinarith, fun h ↦ by nlinarith [hρ.1]⟩
    have hP_eq {Δ : Submodule ℤ (Fin n → ℤ)} (hΔ : IsCompatWith C Δ) (t : ℝ) :
        (Pof Δ).eval t = 0 ↔ primCovol (h t) Δ = ρ := by
      have hsq := (hQof Δ hΔ).2 t
      have hpos := primCovol_pos (h t) Δ
      simp only [Pof, Polynomial.eval_sub, Polynomial.eval_C, ← hsq, sub_eq_zero]
      exact ⟨fun h ↦ by nlinarith [hρ.1], fun h ↦ by rw [h]⟩
    -- For each t ∈ U, pick Δ_t ∈ Ffin maximizing length of its sublevel interval containing t
    have hmax_choice : ∀ t ∈ U, ∃ Δ ∈ Ffin, primCovol (h t) Δ < ρ ∧
        ∀ Λ ∈ Ffin, primCovol (h t) Λ < ρ →
          polySublevelRight (Pof Λ) w t - polySublevelLeft (Pof Λ) u t ≤
            polySublevelRight (Pof Δ) w t - polySublevelLeft (Pof Δ) u t := by
      intro t ⟨htI, Δ₀, hΔ₀, hlt₀⟩
      let St := Ffin.filter fun Δ ↦ primCovol (h t) Δ < ρ
      have hSt_ne : St.Nonempty := ⟨Δ₀, Finset.mem_filter.mpr
        ⟨hmem_Ffin.mpr ⟨hΔ₀, t, Ioo_subset_Icc_self htI, hlt₀.le⟩, hlt₀⟩⟩
      obtain ⟨Δ, hΔ_mem, hΔ_max⟩ := St.exists_max_image
        (fun Δ ↦ polySublevelRight (Pof Δ) w t - polySublevelLeft (Pof Δ) u t) hSt_ne
      exact ⟨Δ, (Finset.mem_filter.mp hΔ_mem).1, (Finset.mem_filter.mp hΔ_mem).2,
        fun Λ hΛF hΛlt ↦ hΔ_max Λ (Finset.mem_filter.mpr ⟨hΛF, hΛlt⟩)⟩
    -- Collect all maximal intervals as a finite set of pairs (a', b')
    let goodPair : ℝ × ℝ → Prop := fun p ↦
      ∃ t ∈ U, ∃ Δ ∈ Ffin, primCovol (h t) Δ < ρ ∧
        (∀ Λ ∈ Ffin, primCovol (h t) Λ < ρ →
          polySublevelRight (Pof Λ) w t - polySublevelLeft (Pof Λ) u t ≤
            polySublevelRight (Pof Δ) w t - polySublevelLeft (Pof Δ) u t) ∧
        p = (polySublevelLeft (Pof Δ) u t, polySublevelRight (Pof Δ) w t)
    have hIall_fin : {p : ℝ × ℝ | goodPair p}.Finite := by
      refine (Ffin.finite_toSet.biUnion fun Δ _ ↦
        finite_range_polySublevel (Pof Δ) u w).subset ?_
      rintro p ⟨t, htU, Δ, hΔF, hΔlt, _, rfl⟩
      exact mem_biUnion hΔF ⟨t, ⟨htU.1, (hP_lt (hmem_Ffin.mp hΔF).1 t).mpr hΔlt⟩, rfl⟩
    let Ifin : Finset (ℝ × ℝ) := hIall_fin.toFinset
    have hIfin_mem {p : ℝ × ℝ} : p ∈ Ifin ↔ goodPair p := hIall_fin.mem_toFinset
    have hIfin_bounds : ∀ p ∈ Ifin, u ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ w := by
      intro p hp
      obtain ⟨t, htU, Δ, hΔF, hΔlt, _, rfl⟩ := hIfin_mem.mp hp
      have hspec := polySublevel_spec htU.1 ((hP_lt (hmem_Ffin.mp hΔF).1 t).mpr hΔlt)
      exact ⟨hspec.1, (lt_trans hspec.2.1 hspec.2.2.1).le, hspec.2.2.2.1⟩
    obtain ⟨I', hI'sub, hI'union, hI'len⟩ :=
      exists_interval_subcover_sum_length_le huw.le Ifin hIfin_bounds
    -- Every point of E ∩ (u, w) lies in ⋃ p ∈ I', Ioo p.1 p.2
    have hEU_sub : E ∩ Ioo u w ⊆ ⋃ p ∈ I', Ioo p.1 p.2 := by
      rw [hI'union]
      intro t ⟨htE, htI⟩
      have htU : t ∈ U := by
        obtain ⟨Δ, hΔ, hlt⟩ := htE.2.2
        exact ⟨htI, Δ, hΔ, lt_of_lt_of_le hlt hδ.2⟩
      obtain ⟨Δ, hΔF, hΔlt, hΔmax⟩ := hmax_choice t htU
      let p : ℝ × ℝ := (polySublevelLeft (Pof Δ) u t, polySublevelRight (Pof Δ) w t)
      have hp_mem : p ∈ Ifin := hIfin_mem.mpr ⟨t, htU, Δ, hΔF, hΔlt, hΔmax, rfl⟩
      have hspec := polySublevel_spec htI ((hP_lt (hmem_Ffin.mp hΔF).1 t).mpr hΔlt)
      exact mem_biUnion hp_mem ⟨hspec.2.1, hspec.2.2.1⟩
    -- Key per-interval measure bound on each p ∈ I'
    have hper_int : ∀ p ∈ I',
        volume.real (E ∩ Icc p.1 p.2) ≤ (C₀ + kmConst C₀ k) * (θ / ρ) ^ α₀ * (p.2 - p.1) := by
      intro p hp
      obtain ⟨t, htU, Δ, hΔF, hΔlt, hΔmax, hp_eq⟩ := hIfin_mem.mp (hI'sub hp)
      rcases p with ⟨a', b'⟩
      obtain ⟨rfl, rfl⟩ : a' = polySublevelLeft (Pof Δ) u t ∧ b' = polySublevelRight (Pof Δ) w t :=
        Prod.mk.inj hp_eq
      have hΔcomp : IsCompatWith C Δ := (hmem_Ffin.mp hΔF).1
      have hspec := polySublevel_spec htU.1 ((hP_lt hΔcomp t).mpr hΔlt)
      have ha'b' : polySublevelLeft (Pof Δ) u t < polySublevelRight (Pof Δ) w t :=
        lt_trans hspec.2.1 hspec.2.2.1
      have hIsub : Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t) ⊆ Icc u w :=
        Icc_subset_Icc hspec.1 hspec.2.2.2.1
      -- Step A: f_Δ ≤ ρ on [a', b'] and sup_{[a', b']} f_Δ ≥ ρ
      have hΔ_le_ρ : ∀ s ∈ Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t),
          primCovol (h s) Δ ≤ ρ := fun s hs ↦ (hP_le hΔcomp s).mp (hspec.2.2.2.2.2.1 s hs)
      have hΔ_sup : ρ ≤ sSup ((fun s ↦ primCovol (h s) Δ) ''
          Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t)) := by
        have hcont_Δ : Continuous fun s ↦ primCovol (h s) Δ := by
          have heq : (fun s ↦ primCovol (h s) Δ) = fun s ↦ Real.sqrt ((Qof Δ).eval s) :=
            funext fun s ↦ by rw [← (hQof Δ hΔcomp).2 s, Real.sqrt_sq (primCovol_pos (h s) Δ).le]
          rw [heq]; exact Real.continuous_sqrt.comp (Qof Δ).continuous
        have hbdd : BddAbove ((fun s ↦ primCovol (h s) Δ) ''
            Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t)) :=
          isCompact_Icc.bddAbove_image hcont_Δ.continuousOn
        by_cases huL : u < polySublevelLeft (Pof Δ) u t
        · have hLρ : primCovol (h (polySublevelLeft (Pof Δ) u t)) Δ = ρ :=
            (hP_eq hΔcomp _).mp (hspec.2.2.2.2.2.2.1 huL)
          exact hLρ ▸ le_csSup hbdd ⟨_, left_mem_Icc.mpr ha'b'.le, rfl⟩
        · by_cases hRw : polySublevelRight (Pof Δ) w t < w
          · have hRρ : primCovol (h (polySublevelRight (Pof Δ) w t)) Δ = ρ :=
              (hP_eq hΔcomp _).mp (hspec.2.2.2.2.2.2.2 hRw)
            exact hRρ ▸ le_csSup hbdd ⟨_, right_mem_Icc.mpr ha'b'.le, rfl⟩
          · have hLu : polySublevelLeft (Pof Δ) u t = u := le_antisymm (not_lt.mp huL) hspec.1
            have hRw' : polySublevelRight (Pof Δ) w t = w :=
              le_antisymm hspec.2.2.2.1 (not_lt.mp hRw)
            rw [hLu, hRw']; exact hA2 Δ hΔcomp
      -- Step B: For EVERY Λ ∈ IsCompatWith C, sup_{[a', b']} f_Λ ≥ ρ (by maximality of [a', b'])
      have hΛ_sup : ∀ Λ, IsCompatWith C Λ →
          ρ ≤ sSup ((fun s ↦ primCovol (h s) Λ) ''
            Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t)) := by
        intro Λ hΛcomp
        by_contra hlt_sup
        push Not at hlt_sup
        have hcont_Λ : Continuous fun s ↦ primCovol (h s) Λ := by
          have heq : (fun s ↦ primCovol (h s) Λ) = fun s ↦ Real.sqrt ((Qof Λ).eval s) :=
            funext fun s ↦ by rw [← (hQof Λ hΛcomp).2 s, Real.sqrt_sq (primCovol_pos (h s) Λ).le]
          rw [heq]; exact Real.continuous_sqrt.comp (Qof Λ).continuous
        have hbdd_Λ : BddAbove ((fun s ↦ primCovol (h s) Λ) ''
            Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t)) :=
          isCompact_Icc.bddAbove_image hcont_Λ.continuousOn
        have hall_lt : ∀ s ∈ Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t),
            primCovol (h s) Λ < ρ := fun s hs ↦
          lt_of_le_of_lt (le_csSup hbdd_Λ ⟨s, hs, rfl⟩) hlt_sup
        have hΛt : primCovol (h t) Λ < ρ := hall_lt t ⟨hspec.2.1.le, hspec.2.2.1.le⟩
        have hΛF : Λ ∈ Ffin :=
          hmem_Ffin.mpr ⟨hΛcomp, t, Ioo_subset_Icc_self htU.1, hΛt.le⟩
        have hΛ_len_le := hΔmax Λ hΛF hΛt
        have hPΛ_neg : ∀ s ∈ Icc (polySublevelLeft (Pof Δ) u t) (polySublevelRight (Pof Δ) w t),
            (Pof Λ).eval s < 0 := fun s hs ↦ (hP_lt hΛcomp s).mpr (hall_lt s hs)
        by_cases huL : u < polySublevelLeft (Pof Δ) u t
        · have hopen := (isOpen_Iio (a := (0 : ℝ))).preimage (Pof Λ).continuous
          obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp hopen _
            (hPΛ_neg _ (left_mem_Icc.mpr ha'b'.le))
          let η := min (ε₀ / 2) ((polySublevelLeft (Pof Δ) u t - u) / 2)
          have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
          let L' := polySublevelLeft (Pof Δ) u t - η
          have huL' : u ≤ L' := by
            have : η ≤ (polySublevelLeft (Pof Δ) u t - u) / 2 := min_le_right _ _
            dsimp only [L']; linarith
          have hL'_neg : ∀ s ∈ Ioo L' (polySublevelRight (Pof Δ) w t), (Pof Λ).eval s < 0 := by
            intro s hs
            by_cases hsL : polySublevelLeft (Pof Δ) u t ≤ s
            · exact hPΛ_neg s ⟨hsL, hs.2.le⟩
            · push Not at hsL
              have hdist : dist s (polySublevelLeft (Pof Δ) u t) < ε₀ := by
                rw [Real.dist_eq, abs_of_neg (by linarith)]
                have : η ≤ ε₀ / 2 := min_le_left _ _
                dsimp only [L'] at hs; linarith [hs.1]
              exact hε₀_ball hdist
          have hmaxΛ := polySublevel_maximal htU.1 ((hP_lt hΛcomp t).mpr hΛt)
            huL' hspec.2.2.2.1 (by dsimp only [L']; linarith [hspec.2.1]) hspec.2.2.1 hL'_neg
          dsimp only [L'] at hmaxΛ
          linarith
        · by_cases hRw : polySublevelRight (Pof Δ) w t < w
          · have hopen := (isOpen_Iio (a := (0 : ℝ))).preimage (Pof Λ).continuous
            obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp hopen _
              (hPΛ_neg _ (right_mem_Icc.mpr ha'b'.le))
            let η := min (ε₀ / 2) ((w - polySublevelRight (Pof Δ) w t) / 2)
            have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
            let R' := polySublevelRight (Pof Δ) w t + η
            have hR'w : R' ≤ w := by
              have : η ≤ (w - polySublevelRight (Pof Δ) w t) / 2 := min_le_right _ _
              dsimp only [R']; linarith
            have hR'_neg : ∀ s ∈ Ioo (polySublevelLeft (Pof Δ) u t) R', (Pof Λ).eval s < 0 := by
              intro s hs
              by_cases hsR : s ≤ polySublevelRight (Pof Δ) w t
              · exact hPΛ_neg s ⟨hs.1.le, hsR⟩
              · push Not at hsR
                have hdist : dist s (polySublevelRight (Pof Δ) w t) < ε₀ := by
                  rw [Real.dist_eq, abs_of_pos (by linarith)]
                  have : η ≤ ε₀ / 2 := min_le_left _ _
                  dsimp only [R'] at hs; linarith [hs.2]
                exact hε₀_ball hdist
            have hmaxΛ := polySublevel_maximal htU.1 ((hP_lt hΛcomp t).mpr hΛt)
              hspec.1 hR'w hspec.2.1 (by dsimp only [R']; linarith [hspec.2.2.1]) hR'_neg
            dsimp only [R'] at hmaxΛ
            linarith
          · have hLu : polySublevelLeft (Pof Δ) u t = u := le_antisymm (not_lt.mp huL) hspec.1
            have hRw' : polySublevelRight (Pof Δ) w t = w :=
              le_antisymm hspec.2.2.2.1 (not_lt.mp hRw)
            rw [hLu, hRw'] at hlt_sup
            exact not_le_of_gt hlt_sup (hA2 Λ hΛcomp)
      -- Step C: Split E ∩ [a', b'] into S₁ (f_Δ < θ) and S₂ (inductive set for insert Δ C at δ')
      let L := polySublevelLeft (Pof Δ) u t
      let R := polySublevelRight (Pof Δ) w t
      let S₁ : Set ℝ := {s : ℝ | s ∈ Icc L R ∧ primCovol (h s) Δ < θ}
      let S₂ : Set ℝ := {s : ℝ | s ∈ Icc L R ∧
        (∀ Γ ∈ insert Δ C, kmThresh ρ k δ' ≤ primCovol (h s) Γ) ∧
        (∃ Ψ, IsCompatWith (insert Δ C) Ψ ∧ primCovol (h s) Ψ < δ')}
      have hsplit_sub : E ∩ Icc L R ⊆ S₁ ∪ S₂ := by
        intro s ⟨hsE, hsI⟩
        by_cases hΔs : primCovol (h s) Δ < θ
        · exact Or.inl ⟨hsI, hΔs⟩
        · push Not at hΔs
          refine Or.inr ⟨hsI, ?_, ?_⟩
          · intro Γ hΓ
            rw [← hθ_eq]
            rcases Finset.mem_insert.mp hΓ with rfl | hΓC
            · exact hΔs
            · exact hsE.2.1 Γ hΓC
          · obtain ⟨Λ, hΛcomp, hΛlt⟩ := hsE.2.2
            have hΛne : Λ ≠ Δ := fun heq ↦ by
              subst heq; linarith
            by_cases hcomp : Δ ≤ Λ ∨ Λ ≤ Δ
            · refine ⟨Λ, ⟨hΛcomp.1, ?_, ?_⟩, lt_of_lt_of_le hΛlt hδ_le_δ'⟩
              · intro hins
                rcases Finset.mem_insert.mp hins with rfl | hmem
                · exact hΛne rfl
                · exact hΛcomp.2.1 hmem
              · intro Γ hΓ
                rcases Finset.mem_insert.mp hΓ with rfl | hΓC
                · exact hcomp.symm
                · exact hΛcomp.2.2 Γ hΓC
            · have hsubmod := primCovol_submodular (h s) hΔcomp.1.1 hΛcomp.1.1
              have hprod_lt : primCovol (h s) (Δ ⊓ Λ) *
                  primCovol (h s) (satSubmodule (Δ ⊔ Λ)) < δ' ^ 2 := by
                have hΔs_le : primCovol (h s) Δ ≤ ρ := hΔ_le_ρ s hsI
                have hδ'sq : δ' ^ 2 = ρ * δ := Real.sq_sqrt (mul_nonneg hρ.1.le hδ.1.le)
                rw [hδ'sq]
                have h1 : primCovol (h s) Δ * primCovol (h s) Λ < ρ * δ := by
                  have hΔpos := primCovol_pos (h s) Δ
                  have hΛpos := primCovol_pos (h s) Λ
                  nlinarith
                exact lt_of_le_of_lt hsubmod h1
              have heither : primCovol (h s) (Δ ⊓ Λ) < δ' ∨
                  primCovol (h s) (satSubmodule (Δ ⊔ Λ)) < δ' := by
                by_contra hboth; push Not at hboth
                have : δ' ^ 2 ≤ primCovol (h s) (Δ ⊓ Λ) *
                    primCovol (h s) (satSubmodule (Δ ⊔ Λ)) := by nlinarith
                linarith
              rcases heither with hinf_lt | hsup_lt
              · rcases compat_inf_cases hΔcomp hΛcomp hcomp with hbot | hmemC | hcompat
                · exfalso
                  rw [hbot, primCovol_bot] at hinf_lt
                  linarith [hρ.2, hδ'_mem.2]
                · exfalso
                  have := hsE.2.1 _ hmemC
                  linarith
                · exact ⟨Δ ⊓ Λ, hcompat, hinf_lt⟩
              · rcases compat_sup_cases hC hΔcomp hΛcomp hcomp with htop | hmemC | hcompat
                · exfalso
                  rw [htop, primCovol_top] at hsup_lt
                  linarith [hρ.2, hδ'_mem.2]
                · exfalso
                  have := hsE.2.1 _ hmemC
                  linarith
                · exact ⟨satSubmodule (Δ ⊔ Λ), hcompat, hsup_lt⟩
      -- Step D: Bound S₁ via (C₀, α₀)-goodness and S₂ via IH
      have hS₁_bd : volume.real S₁ ≤ C₀ * (θ / ρ) ^ α₀ * (R - L) :=
        volume_real_sqrt_poly_lt_le hD (hQof Δ hΔcomp).1
          (fun s ↦ (primCovol_pos (h s) Δ).le) (hQof Δ hΔcomp).2 ha'b' hρ.1 hΔ_sup hθ_pos
      have hflag' := isPrimitiveFlag_insert hC hΔcomp
      have hcard' : (n - 1) - (insert Δ C).card = k := by rw [hflag'.2]; omega
      have hA1' : ∀ Γ ∈ insert Δ C, ∀ s ∈ Icc L R, primCovol (h s) Γ ≤ ρ := fun Γ hΓ s hs ↦ by
        rcases Finset.mem_insert.mp hΓ with rfl | hΓC
        · exact hΔ_le_ρ s hs
        · exact hA1 Γ hΓC s (hIsub hs)
      have hA2' : ∀ Ψ, IsCompatWith (insert Δ C) Ψ →
          ρ ≤ sSup ((fun s ↦ primCovol (h s) Ψ) '' Icc L R) := fun Ψ hΨ ↦ by
        refine hΛ_sup Ψ ⟨hΨ.1, fun hmem ↦ hΨ.2.1 (Finset.mem_insert_of_mem hmem),
          fun Γ hΓ ↦ hΨ.2.2 Γ (Finset.mem_insert_of_mem hΓ)⟩
      have hS₂_bd : volume.real S₂ ≤ kmConst C₀ k * (θ / ρ) ^ α₀ * (R - L) := by
        rw [hθ_eq]
        exact ih L R ha'b' (insert Δ C) hflag'.1 hcard' hA1' hA2' δ' hδ'_mem
      have hS₁_fin : volume S₁ ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) (measure_mono fun _ hs ↦ hs.1)
      have hS₂_fin : volume S₂ ≠ ⊤ :=
        ne_top_of_le_ne_top (by simp) (measure_mono fun _ hs ↦ hs.1)
      have hU_fin : volume (S₁ ∪ S₂) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hS₁_fin, hS₂_fin⟩) (measure_union_le S₁ S₂)
      calc volume.real (E ∩ Icc L R)
          ≤ volume.real (S₁ ∪ S₂) := measureReal_mono hsplit_sub hU_fin
        _ ≤ volume.real S₁ + volume.real S₂ := measureReal_union_le S₁ S₂
        _ ≤ C₀ * (θ / ρ) ^ α₀ * (R - L) + kmConst C₀ k * (θ / ρ) ^ α₀ * (R - L) :=
            add_le_add hS₁_bd hS₂_bd
        _ = (C₀ + kmConst C₀ k) * (θ / ρ) ^ α₀ * (R - L) := by ring
    -- Step E: Combine via finite subadditivity and ∑ |p| ≤ 2 * (w - u)
    have hE_fin : volume E ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp) (measure_mono fun _ ht ↦ ht.1)
    have hE_eq_open : volume.real E ≤ volume.real (E ∩ Ioo u w) := by
      have hsub_uw : E ⊆ (E ∩ Ioo u w) ∪ ({u, w} : Set ℝ) := fun t ht ↦ by
        by_cases htu : t = u
        · exact Or.inr (Or.inl htu)
        · by_cases htw : t = w
          · exact Or.inr (Or.inr htw)
          · exact Or.inl ⟨ht, ⟨lt_of_le_of_ne ht.1.1 (Ne.symm htu),
              lt_of_le_of_ne ht.1.2 htw⟩⟩
      have huw_zero : volume ({u, w} : Set ℝ) = 0 := by
        rw [← Set.union_singleton, measure_union_null Real.volume_singleton Real.volume_singleton]
      have hfin1 : volume (E ∩ Ioo u w) ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
      have hfin_u : volume ((E ∩ Ioo u w) ∪ ({u, w} : Set ℝ)) ≠ ⊤ :=
        ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin1, by simp [huw_zero]⟩)
          (measure_union_le _ _)
      calc volume.real E
          ≤ volume.real ((E ∩ Ioo u w) ∪ ({u, w} : Set ℝ)) := measureReal_mono hsub_uw hfin_u
        _ ≤ volume.real (E ∩ Ioo u w) + volume.real ({u, w} : Set ℝ) := measureReal_union_le _ _
        _ = volume.real (E ∩ Ioo u w) := by simp [Measure.real, huw_zero]
    have hsub_union : E ∩ Ioo u w ⊆ ⋃ p ∈ I', (E ∩ Icc p.1 p.2) := fun t ht ↦ by
      obtain ⟨p, hp, htp⟩ := mem_iUnion₂.mp (hEU_sub ht)
      exact mem_biUnion hp ⟨ht.1, Ioo_subset_Icc_self htp⟩
    have hsum_bd : volume.real (E ∩ Ioo u w) ≤ ∑ p ∈ I', volume.real (E ∩ Icc p.1 p.2) := by
      have hfin_p (p : ℝ × ℝ) : volume (E ∩ Icc p.1 p.2) ≠ ⊤ :=
        ne_top_of_le_ne_top hE_fin (measure_mono inter_subset_left)
      have hvol_le : volume (E ∩ Ioo u w) ≤ ∑ p ∈ I', volume (E ∩ Icc p.1 p.2) :=
        (measure_mono hsub_union).trans (measure_biUnion_finset_le I' _)
      have hfin_sum : ∑ p ∈ I', volume (E ∩ Icc p.1 p.2) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun p _ ↦ hfin_p p
      calc volume.real (E ∩ Ioo u w)
          = (volume (E ∩ Ioo u w)).toReal := rfl
        _ ≤ (∑ p ∈ I', volume (E ∩ Icc p.1 p.2)).toReal :=
            ENNReal.toReal_mono hfin_sum hvol_le
        _ = ∑ p ∈ I', volume.real (E ∩ Icc p.1 p.2) :=
            ENNReal.toReal_sum fun p _ ↦ hfin_p p
    calc volume.real E
        ≤ volume.real (E ∩ Ioo u w) := hE_eq_open
      _ ≤ ∑ p ∈ I', volume.real (E ∩ Icc p.1 p.2) := hsum_bd
      _ ≤ ∑ p ∈ I', (C₀ + kmConst C₀ k) * (θ / ρ) ^ α₀ * (p.2 - p.1) :=
          Finset.sum_le_sum hper_int
      _ = (C₀ + kmConst C₀ k) * (θ / ρ) ^ α₀ * ∑ p ∈ I', (p.2 - p.1) := by
          rw [← Finset.mul_sum]
      _ ≤ (C₀ + kmConst C₀ k) * (θ / ρ) ^ α₀ * (2 * (w - u)) := by
          have hfac : 0 ≤ (C₀ + kmConst C₀ k) * (θ / ρ) ^ α₀ :=
            mul_nonneg (add_nonneg hC₀_pos.le (kmConst_nonneg hC₀_pos.le k))
              (Real.rpow_nonneg (div_nonneg hθ_pos.le hρ.1.le) _)
          exact mul_le_mul_of_nonneg_left hI'len hfac
      _ = kmConst C₀ (k + 1) * (θ / ρ) ^ α₀ * (w - u) := by
          dsimp only [kmConst]; ring

end InductiveCovering

/-! ### 3. Reduction from Minkowski systole and main theorem -/

section MainTheorem

private lemma exists_rank1_primCovol_lt_of_systole_lt {n : ℕ} (hn : 2 ≤ n) (g : SL(n, ℝ))
    {ε : ℝ} (hsys : cosetMinkowskiSystole (QuotientGroup.mk g) < ε) :
    ∃ Δ : Submodule ℤ (Fin n → ℤ), IsProperPrimitive Δ ∧ primCovol g Δ < ε := by
  have _ : NeZero n := ⟨by omega⟩
  obtain ⟨w, hw_mem, hw_ne, hw_norm⟩ := exists_norm_eq_cosetMinkowskiSystole (QuotientGroup.mk g)
  rw [unimodularLatticeOfCoset_mk, mem_unimodularLatticeOfMatrix_iff] at hw_mem
  obtain ⟨z, hz_eq⟩ := hw_mem
  have hz_ne : z ≠ 0 := fun h0 ↦ hw_ne <| by rw [← hz_eq, h0]; ext i; simp [Matrix.mulVec]
  let M : Submodule ℤ (Fin n → ℤ) := Submodule.span ℤ {z}
  let Δ : Submodule ℤ (Fin n → ℤ) := satSubmodule M
  have hM_li : LinearIndependent ℤ (fun _ : Fin 1 ↦ z) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton] at hc
    by_contra hc0
    apply hz_ne; ext j
    exact (mul_eq_zero.mp (congrFun hc j)).resolve_left hc0
  have hM_span : Submodule.span ℤ (range fun _ : Fin 1 ↦ z) = M := by
    congr 1; ext x; simp
  have hM_fr : Module.finrank ℤ M = 1 := by
    let b : Module.Basis (Fin 1) ℤ M := (Module.Basis.span hM_li).map (LinearEquiv.ofEq _ _ hM_span)
    rw [Module.finrank_eq_card_basis b, Fintype.card_fin]
  have hΔ_fr : Module.finrank ℤ Δ = 1 := by rw [finrank_satSubmodule, hM_fr]
  have hΔ_prop : IsProperPrimitive Δ :=
    ⟨isPrimitiveSubmodule_satSubmodule M, by omega, by omega⟩
  have hcov_le : primCovol g Δ ≤ ‖slFrameWedge g (fun _ : Fin 1 ↦ z)‖ :=
    primCovol_le_of_same_finrank g hM_li (hM_span ▸ le_satSubmodule M) hΔ_fr
  have hnorm_eq : ‖slFrameWedge g (fun _ : Fin 1 ↦ z)‖ = ‖w‖ := by
    rw [norm_slFrameWedge_one, hz_eq]
  exact ⟨Δ, hΔ_prop, lt_of_le_of_lt (hcov_le.trans_eq (hnorm_eq.trans hw_norm)) hsys⟩

/-- Core Dani–Margulis / Kleinbock–Margulis quantitative polynomial non-divergence theorem
formulated directly in terms of `Dynamics.slFrameWedge`. -/
theorem daniMargulis_nonDivergence_core {n : ℕ} (hn : 2 ≤ n) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ (a b : ℝ), a < b → ∀ ρ ∈ Ioc (0 : ℝ) 1,
        ∀ h : ℝ → SL(n, ℝ), IsPolynomialSLMap d h →
          (∀ (ℓ : ℕ), 1 ≤ ℓ → ℓ ≤ n - 1 →
            ∀ v : Fin ℓ → (Fin n → ℤ), IsPrimitiveIntFrame v →
              ρ ≤ sSup ((fun t : ℝ ↦ ‖slFrameWedge (h t) v‖) '' Icc a b)) →
          ∀ ε ∈ Ioc (0 : ℝ) ρ,
            volume.real {t : ℝ | t ∈ Icc a b ∧
              cosetMinkowskiSystole (QuotientGroup.mk (h t)) < ε} ≤ C * (ε / ρ) ^ α * (b - a) := by
  let D : ℕ := 2 * (n - 1) * d
  let C₀ : ℝ := ((D : ℝ) + 1) * (2 * (D : ℝ) + 1)
  let α₀ : ℝ := (2 : ℝ) / (D : ℝ)
  let C : ℝ := kmConst C₀ (n - 1)
  let α : ℝ := α₀ / (2 : ℝ) ^ (n - 1)
  have hD_pos : 0 < (D : ℝ) := by
    have hD1 : 1 ≤ D := by
      dsimp only [D]
      have hnm : 1 ≤ n - 1 := by omega
      nlinarith
    positivity
  have hC₀_pos : 0 < C₀ := by dsimp only [C₀]; positivity
  have hC_pos : 0 < C := kmConst_pos hC₀_pos (by omega)
  have hα_pos : 0 < α := by dsimp only [α, α₀]; positivity
  refine ⟨C, α, hC_pos, hα_pos, fun a b hab ρ hρ h hh hsup ε hε ↦ ?_⟩
  have hflag0 : IsPrimitiveFlag (∅ : Finset (Submodule ℤ (Fin n → ℤ))) := ⟨by simp, by simp⟩
  have hA2_0 : ∀ Δ, IsCompatWith (∅ : Finset (Submodule ℤ (Fin n → ℤ))) Δ →
      ρ ≤ sSup ((fun t ↦ primCovol (h t) Δ) '' Icc a b) := fun Δ hΔ ↦ by
    have hprim_frame : IsPrimitiveIntFrame (primBasis Δ) :=
      (isPrimitiveIntFrame_iff_isPrimitiveSubmodule (linearIndependent_primBasis Δ)).mpr
        (by rw [span_primBasis]; exact hΔ.1.1)
    simpa [primCovol_def] using
      hsup (Module.finrank ℤ Δ) hΔ.1.2.1 hΔ.1.2.2 (primBasis Δ) hprim_frame
  have hkm := km_inductive_covering hn hd hh hρ (n - 1) a b hab ∅ hflag0 (by simp)
    (by simp) hA2_0 ε hε
  have hsub : {t : ℝ | t ∈ Icc a b ∧ cosetMinkowskiSystole (QuotientGroup.mk (h t)) < ε} ⊆
      {t : ℝ | t ∈ Icc a b ∧
        (∀ Γ ∈ (∅ : Finset (Submodule ℤ (Fin n → ℤ))),
          kmThresh ρ (n - 1) ε ≤ primCovol (h t) Γ) ∧
        (∃ Δ, IsCompatWith (∅ : Finset (Submodule ℤ (Fin n → ℤ))) Δ ∧ primCovol (h t) Δ < ε)} := by
    intro t ⟨htI, hsys⟩
    obtain ⟨Δ, hΔ, hlt⟩ := exists_rank1_primCovol_lt_of_systole_lt hn (h t) hsys
    exact ⟨htI, by simp, Δ, ⟨hΔ, by simp, by simp⟩, hlt⟩
  have hfin : volume {t : ℝ | t ∈ Icc a b ∧
      (∀ Γ ∈ (∅ : Finset (Submodule ℤ (Fin n → ℤ))),
        kmThresh ρ (n - 1) ε ≤ primCovol (h t) Γ) ∧
      (∃ Δ, IsCompatWith (∅ : Finset (Submodule ℤ (Fin n → ℤ))) Δ ∧ primCovol (h t) Δ < ε)} ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (measure_mono fun _ ht ↦ ht.1)
  have hrpow_eq : (kmThresh ρ (n - 1) ε / ρ) ^ α₀ = (ε / ρ) ^ α := by
    dsimp only [kmThresh, α]
    rw [mul_div_cancel_left₀ _ hρ.1.ne', ← Real.rpow_mul (div_nonneg hε.1.le hρ.1.le)]
    congr 1; ring
  exact (measureReal_mono hsub hfin).trans (hrpow_eq ▸ hkm)

end MainTheorem

end Dynamics
