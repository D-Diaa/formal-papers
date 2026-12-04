/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit
public import Mathlib.Analysis.Complex.Basic

/-!
# Box-Bounded Moore Symbol Vanishing and Archimedean Product Splitting

Establishes under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit`, triviality of every
norm-box-bounded real `2`-cocycle on finite archimedean products of special linear groups at rank
`5 ≤ N`:

1. **Norm-Box Boundedness Propagation in `CentralCover (SL_N(K)) α` (`coverSym_bounded`)**:
   tracks entrywise matrix and inverse-matrix norm bounds `InMatBox` through `liftGen`, `liftWeyl`,
   `liftDiag`, and `coverSym`, proving that `BoxBounded α` forces `coverSym` to be bounded on
   norm-bounded subsets of `Kˣ × Kˣ`.
2. **Archimedean Steinberg Symbol Vanishing (`real_cover_split`, `complex_cover_split`)**:
   combines fractional-part bounded Cauchy linearity on `ℝ` and evaluation at `a = 1 / 2` with
   compact unit-circle power cancellation on `ℂ` to show `coverSym = 0`, deducing `IsCoboundary`
   on `SL_N(ℝ)` and `SL_N(ℂ)` via `field_cover_split`.
3. **Commutator Generation and Finite Archimedean Product Splitting (`arch_prod_split`)**:
   proves commutator generation of `SL_N(K)` (`5 ≤ N`) and central commutation of factor sections
   across finite products `(I₁ → SL_N(ℝ)) × (I₂ → SL_N(ℂ))` (`[Fintype I₁] [Fintype I₂]`).
-/

public noncomputable section

open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergBarComplex
open PaperLib.Algebra.KTheory.GarlandSiegel.BarCocycleDuality
open PaperLib.Algebra.KTheory.GarlandSiegel.SteinbergCoverLift
open PaperLib.Algebra.KTheory.GarlandSiegel.CoverTorusSymbol
open PaperLib.Algebra.KTheory.GarlandSiegel.FieldBruhatSplit
open scoped BigOperators commutatorElement

namespace PaperLib.Algebra.KTheory.GarlandSiegel.ContinuousMooreSplit

universe u v

/-! ### 1. Matrix Norm Boxes and Boundedness Propagation to `coverSym` -/

/-- Entrywise norm bound `‖g_{ij}‖ ≤ R ∧ ‖(g⁻¹)_{ij}‖ ≤ R` on `SL_N(K)`
(`\label{def:gs-cms-box}`). -/
@[expose]
def InMatBox {N : ℕ} {K : Type u} [NormedField K] (R : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin N) K) : Prop :=
  ∀ i j : Fin N, ‖g.1 i j‖ ≤ R ∧ ‖(g⁻¹).1 i j‖ ≤ R

/-- The identity matrix lies in `InMatBox R` whenever `1 ≤ R` (`\label{def:gs-cms-box}`). -/
@[simp]
theorem inMatBox_one {N : ℕ} {K : Type u} [NormedField K] {R : ℝ} (hR : 1 ≤ R) :
    InMatBox R (1 : Matrix.SpecialLinearGroup (Fin N) K) := by
  intro i j
  rw [inv_one]
  refine ⟨?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      change ‖(1 : Matrix (Fin N) (Fin N) K) i i‖ ≤ R
      rw [Matrix.one_apply_eq, norm_one]
      exact hR
    · change ‖(1 : Matrix (Fin N) (Fin N) K) i j‖ ≤ R
      rw [Matrix.one_apply_ne hij, norm_zero]
      linarith
  · by_cases hij : i = j
    · subst hij
      change ‖(1 : Matrix (Fin N) (Fin N) K) i i‖ ≤ R
      rw [Matrix.one_apply_eq, norm_one]
      exact hR
    · change ‖(1 : Matrix (Fin N) (Fin N) K) i j‖ ≤ R
      rw [Matrix.one_apply_ne hij, norm_zero]
      linarith

/-- Uniform boundedness of `α : SL_N(K) × SL_N(K) → ℝ` on every matrix norm box `InMatBox R`
(`\label{def:gs-cms-box}`). -/
@[expose]
def BoxBounded {N : ℕ} {K : Type u} [NormedField K]
    (α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 ≤ M ∧
    ∀ g h : Matrix.SpecialLinearGroup (Fin N) K,
      InMatBox R g → InMatBox R h → |α (g, h)| ≤ M

/-- Uniform boundedness of `α` on every componentwise norm box of an archimedean product
`(I₁ → SL_N(ℝ)) × (I₂ → SL_N(ℂ))` (`\label{def:gs-cms-box}`). -/
@[expose]
def ArchBoxBounded {N : ℕ} {I₁ : Type u} {I₂ : Type v}
    (α : ((I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
          (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ)) ×
        ((I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
          (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ)) → ℝ) : Prop :=
  ∀ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 ≤ M ∧
    ∀ x y : (I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
        (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ),
      (∀ i : I₁, InMatBox R (x.1 i)) → (∀ j : I₂, InMatBox R (x.2 j)) →
      (∀ i : I₁, InMatBox R (y.1 i)) → (∀ j : I₂, InMatBox R (y.2 j)) →
      |α (x, y)| ≤ M

/-- Constant-shift normalization preserves `BoxBounded` (`\label{prop:gs-cms-prop}`). -/
theorem boxBounded_norm {N : ℕ} {K : Type u} [NormedField K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    (hBdd : BoxBounded α) :
    BoxBounded (normCocycle α) := by
  intro R hR
  obtain ⟨M, hM0, hM⟩ := hBdd R hR
  refine ⟨M + |α (1, 1)|, by positivity, fun g h hg hh ↦ ?_⟩
  change |α (g, h) - α (1, 1)| ≤ M + |α (1, 1)|
  have h1 := abs_sub (α (g, h)) (α (1, 1))
  have h2 := hM g h hg hh
  linarith

private def CoverBox {N : ℕ} {K : Type u} [NormedField K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    (R M : ℝ) (z : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α) : Prop :=
  InMatBox R z.base ∧ |z.fiber| ≤ M

private theorem matBox_mono {N : ℕ} {K : Type u} [NormedField K] {R₁ R₂ : ℝ} (hle : R₁ ≤ R₂)
    {g : Matrix.SpecialLinearGroup (Fin N) K} (hg : InMatBox R₁ g) :
    InMatBox R₂ g :=
  fun i j ↦ ⟨(hg i j).1.trans hle, (hg i j).2.trans hle⟩

private theorem matBox_mul {N : ℕ} {K : Type u} [NormedField K] {R₁ R₂ : ℝ}
    (hR₁ : 1 ≤ R₁) (hR₂ : 1 ≤ R₂)
    {g h : Matrix.SpecialLinearGroup (Fin N) K} (hg : InMatBox R₁ g) (hh : InMatBox R₂ h) :
    InMatBox (max 1 ((N : ℝ) * R₁ * R₂)) (g * h) := by
  have hmul_raw : ∀ {A B : Matrix (Fin N) (Fin N) K} {S₁ S₂ : ℝ},
      0 ≤ S₁ → 0 ≤ S₂ → (∀ i j, ‖A i j‖ ≤ S₁) → (∀ i j, ‖B i j‖ ≤ S₂) →
      ∀ i j, ‖(A * B) i j‖ ≤ (N : ℝ) * S₁ * S₂ := by
    intro A B S₁ S₂ hS₁ _ hA hB i j
    rw [Matrix.mul_apply]
    calc ‖∑ q : Fin N, A i q * B q j‖
        ≤ ∑ q : Fin N, ‖A i q * B q j‖ := norm_sum_le _ _
      _ ≤ ∑ _q : Fin N, S₁ * S₂ := by
          refine Finset.sum_le_sum fun q _ ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hA i q) (hB q j) (norm_nonneg _) hS₁
      _ = (N : ℝ) * S₁ * S₂ := by
          simp [mul_assoc]
  intro i j
  refine ⟨?_, ?_⟩
  · exact (hmul_raw (by linarith) (by linarith) (fun p q ↦ (hg p q).1)
      (fun p q ↦ (hh p q).1) i j).trans (le_max_right _ _)
  · rw [mul_inv_rev]
    have hbound : ‖(h⁻¹ * g⁻¹).1 i j‖ ≤ (N : ℝ) * R₂ * R₁ :=
      hmul_raw (by linarith) (by linarith) (fun p q ↦ (hh p q).2) (fun p q ↦ (hg p q).2) i j
    have hcomm : (N : ℝ) * R₂ * R₁ = (N : ℝ) * R₁ * R₂ := by ring
    rw [hcomm] at hbound
    exact hbound.trans (le_max_right _ _)

private theorem coverBox_mul {N : ℕ} {K : Type u} [NormedField K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hBdd : BoxBounded α) {R₁ M₁ R₂ M₂ : ℝ} (hR₁ : 1 ≤ R₁) (hM₁ : 0 ≤ M₁)
    (hR₂ : 1 ≤ R₂) (hM₂ : 0 ≤ M₂) :
    ∃ R₃ M₃ : ℝ, 1 ≤ R₃ ∧ 0 ≤ M₃ ∧
      ∀ x y : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α,
        CoverBox R₁ M₁ x → CoverBox R₂ M₂ y → CoverBox R₃ M₃ (x * y) := by
  let R₀ := max R₁ R₂
  have hR₀ : 1 ≤ R₀ := hR₁.trans (le_max_left _ _)
  obtain ⟨M₀, hM₀, hα⟩ := hBdd R₀ hR₀
  refine ⟨max 1 ((N : ℝ) * R₁ * R₂), M₁ + M₂ + M₀, le_max_left _ _, by positivity,
    fun x y hx hy ↦ ⟨matBox_mul hR₁ hR₂ hx.1 hy.1, ?_⟩⟩
  change |x.fiber + y.fiber + α (x.base, y.base)| ≤ M₁ + M₂ + M₀
  have hα_xy : |α (x.base, y.base)| ≤ M₀ :=
    hα x.base y.base (matBox_mono (le_max_left _ _) hx.1) (matBox_mono (le_max_right _ _) hy.1)
  have hxf : |x.fiber| ≤ M₁ := hx.2
  have hyf : |y.fiber| ≤ M₂ := hy.2
  have htri1 := abs_add_le (x.fiber + y.fiber) (α (x.base, y.base))
  have htri2 := abs_add_le x.fiber y.fiber
  linarith

private theorem coverBox_inv {N : ℕ} {K : Type u} [NormedField K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hBdd : BoxBounded α) {R₁ M₁ : ℝ} (hR₁ : 1 ≤ R₁) (hM₁ : 0 ≤ M₁) :
    ∃ M₂ : ℝ, 0 ≤ M₂ ∧
      ∀ x : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α,
        CoverBox R₁ M₁ x → CoverBox R₁ M₂ x⁻¹ := by
  obtain ⟨M₀, hM₀, hα⟩ := hBdd R₁ hR₁
  refine ⟨M₁ + M₀, by positivity, fun x hx ↦ ⟨?_, ?_⟩⟩
  · intro i j
    change ‖(x.base⁻¹).1 i j‖ ≤ R₁ ∧ ‖(x.base⁻¹⁻¹).1 i j‖ ≤ R₁
    rw [inv_inv]
    exact ⟨(hx.1 i j).2, (hx.1 i j).1⟩
  · change |-x.fiber - α (x.base, x.base⁻¹)| ≤ M₁ + M₀
    have hinv_box : InMatBox R₁ x.base⁻¹ := fun i j ↦ by
      rw [inv_inv]
      exact ⟨(hx.1 i j).2, (hx.1 i j).1⟩
    have hxf : |x.fiber| ≤ M₁ := hx.2
    have hα_x := hα x.base x.base⁻¹ hx.1 hinv_box
    have htri := abs_sub (-x.fiber) (α (x.base, x.base⁻¹))
    rw [abs_neg] at htri
    linarith

private theorem coverBox_comm {N : ℕ} {K : Type u} [NormedField K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hBdd : BoxBounded α) {R₁ M₁ R₂ M₂ : ℝ} (hR₁ : 1 ≤ R₁) (hM₁ : 0 ≤ M₁)
    (hR₂ : 1 ≤ R₂) (hM₂ : 0 ≤ M₂) :
    ∃ R₃ M₃ : ℝ, 1 ≤ R₃ ∧ 0 ≤ M₃ ∧
      ∀ x y : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) α,
        CoverBox R₁ M₁ x → CoverBox R₂ M₂ y → CoverBox R₃ M₃ ⁅x, y⁆ := by
  obtain ⟨Mi₁, hMi₁, hinv₁⟩ := coverBox_inv (α := α) hBdd hR₁ hM₁
  obtain ⟨Mi₂, hMi₂, hinv₂⟩ := coverBox_inv (α := α) hBdd hR₂ hM₂
  obtain ⟨Ra, Ma, hRa, hMa, hmul_a⟩ := coverBox_mul (α := α) hBdd hR₁ hM₁ hR₂ hM₂
  obtain ⟨Rb, Mb, hRb, hMb, hmul_b⟩ := coverBox_mul (α := α) hBdd hRa hMa hR₁ hMi₁
  obtain ⟨Rc, Mc, hRc, hMc, hmul_c⟩ := coverBox_mul (α := α) hBdd hRb hMb hR₂ hMi₂
  refine ⟨Rc, Mc, hRc, hMc, fun x y hx hy ↦ ?_⟩
  rw [commutatorElement_def]
  exact hmul_c _ _ (hmul_b _ _ (hmul_a x y hx hy) (hinv₁ x hx)) (hinv₂ y hy)

private theorem matBox_transvec {N : ℕ} {K : Type u} [NormedField K]
    {i j : Fin N} (hij : i ≠ j) {r : K} {B : ℝ} (hB : 1 ≤ B) (hr : ‖r‖ ≤ B) :
    InMatBox (1 + B) (slTransvec hij r) := by
  have hinv_eq : (slTransvec hij r)⁻¹ = slTransvec hij (-r) := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    change Matrix.transvection i j r * Matrix.transvection i j (-r) = 1
    rw [Matrix.transvection_mul_transvection_same i j hij r (-r), add_neg_cancel]
    simp [Matrix.transvection]
  have hentry : ∀ {s : K}, ‖s‖ ≤ B → ∀ p q : Fin N, ‖(slTransvec hij s).1 p q‖ ≤ 1 + B := by
    intro s hs p q
    rw [slTransvec_coe, Matrix.transvection, Matrix.add_apply]
    calc ‖(1 : Matrix (Fin N) (Fin N) K) p q + Matrix.single i j s p q‖
        ≤ ‖(1 : Matrix (Fin N) (Fin N) K) p q‖ + ‖Matrix.single i j s p q‖ := norm_add_le _ _
      _ ≤ 1 + B := by
          refine add_le_add ?_ ?_
          · by_cases hpq : p = q
            · subst hpq
              rw [Matrix.one_apply_eq, norm_one]
            · rw [Matrix.one_apply_ne hpq, norm_zero]
              linarith
          · by_cases hidx : i = p ∧ j = q
            · rcases hidx with ⟨rfl, rfl⟩
              simp [hs]
            · simp only [Matrix.single_apply, hidx, ↓reduceIte, norm_zero]
              linarith
  intro p q
  rw [hinv_eq]
  exact ⟨hentry hr p q, hentry (by rw [norm_neg]; exact hr) p q⟩

/-- If `BoxBounded α`, then `coverSym hN` is uniformly bounded on every norm-bounded box in
`Kˣ × Kˣ` (`\label{prop:gs-cms-prop}`). -/
theorem coverSym_bounded {N : ℕ} (hN : 5 ≤ N) {K : Type u} [NormedField K]
    {α : Matrix.SpecialLinearGroup (Fin N) K × Matrix.SpecialLinearGroup (Fin N) K → ℝ}
    [Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) α)]
    (hBdd : BoxBounded α) (B : ℝ) (hB : 1 ≤ B) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ u w : Kˣ,
      ‖(u : K)‖ ≤ B → ‖((u⁻¹ : Kˣ) : K)‖ ≤ B →
      ‖(w : K)‖ ≤ B → ‖((w⁻¹ : Kˣ) : K)‖ ≤ B →
      |coverSym hN (α := α) u w| ≤ M := by
  have h1B : (1 : ℝ) ≤ 1 + B := by linarith
  obtain ⟨Rg, Mg, hRg, hMg, hcomm_g⟩ :=
    coverBox_comm (α := α) hBdd h1B le_rfl h1B le_rfl
  have hgen_box : ∀ {a b : Fin N} (hab : a ≠ b) {r : K}, ‖r‖ ≤ B →
      CoverBox Rg Mg (liftGen hN (α := α) hab r) := by
    intro a b hab r hr
    let m := thirdIdx (by omega : 3 ≤ N) a b
    have hm1 : a ≠ m := (thirdIdx_ne (by omega : 3 ≤ N) a b).1.symm
    have hm2 : m ≠ b := (thirdIdx_ne (by omega : 3 ≤ N) a b).2
    let x1 : CentralCover _ α := ⟨slTransvec hm1 (1 : K), 0⟩
    let x2 : CentralCover _ α := ⟨slTransvec hm2 r, 0⟩
    have hlg : liftGen hN (α := α) hab r = ⁅x1, x2⁆ := by
      have heq1 : ⁅x1, x2⁆ = liftComm (α := α) (slTransvec hm1 1) (slTransvec hm2 r) :=
        comm_eq_lift x1 x2
      have heq2 : ⁅liftGen hN (α := α) hm1 (1 : K), liftGen hN hm2 r⁆ =
          liftComm (α := α) (slTransvec hm1 1) (slTransvec hm2 r) := by
        rw [comm_eq_lift, liftGen_base, liftGen_base]
      rw [heq1, ← heq2, liftGen_chain hN hm1 hm2 hab 1 r, one_mul]
    rw [hlg]
    exact hcomm_g _ _
      ⟨matBox_transvec hm1 hB (by rw [norm_one]; exact hB), by simp [x1]⟩
      ⟨matBox_transvec hm2 hB hr, by simp [x2]⟩
  obtain ⟨Rw1, Mw1, hRw1, hMw1, hmul_w1⟩ := coverBox_mul (α := α) hBdd hRg hMg hRg hMg
  obtain ⟨Rw, Mw, hRw, hMw, hmul_w⟩ := coverBox_mul (α := α) hBdd hRw1 hMw1 hRg hMg
  have hweyl_box : ∀ {a b : Fin N} (hab : a ≠ b) {v : Kˣ},
      ‖(v : K)‖ ≤ B → ‖((v⁻¹ : Kˣ) : K)‖ ≤ B →
      CoverBox Rw Mw (liftWeyl hN (α := α) hab v) := by
    intro a b hab v hv hvi
    change CoverBox Rw Mw
      (liftGen hN hab (v : K) * liftGen hN hab.symm (-((v⁻¹ : Kˣ) : K)) *
        liftGen hN hab (v : K))
    exact hmul_w _ _
      (hmul_w1 _ _ (hgen_box hab hv) (hgen_box hab.symm (by rw [norm_neg]; exact hvi)))
      (hgen_box hab hv)
  obtain ⟨Mwi, hMwi, hinv_w⟩ := coverBox_inv (α := α) hBdd hRw hMw
  obtain ⟨Rd, Md, hRd, hMd, hmul_d⟩ := coverBox_mul (α := α) hBdd hRw hMw hRw hMwi
  have hdiag_box : ∀ {a b : Fin N} (hab : a ≠ b) {v : Kˣ},
      ‖(v : K)‖ ≤ B → ‖((v⁻¹ : Kˣ) : K)‖ ≤ B →
      CoverBox Rd Md (liftDiag hN (α := α) hab v) := by
    intro a b hab v hv hvi
    change CoverBox Rd Md (liftWeyl hN hab v * (liftWeyl hN hab 1)⁻¹)
    have h1_norm : ‖((1 : Kˣ) : K)‖ ≤ B := by
      rw [Units.val_one, norm_one]
      exact hB
    have h1i_norm : ‖(((1 : Kˣ)⁻¹ : Kˣ) : K)‖ ≤ B := by
      rw [inv_one, Units.val_one, norm_one]
      exact hB
    exact hmul_d _ _ (hweyl_box hab hv hvi) (hinv_w _ (hweyl_box hab h1_norm h1i_norm))
  obtain ⟨Rs, Ms, _, hMs, hcomm_s⟩ := coverBox_comm (α := α) hBdd hRd hMd hRd hMd
  refine ⟨Ms, hMs, fun u w hu hui hw hwi ↦ ?_⟩
  let h01 : (⟨0, by omega⟩ : Fin N) ≠ ⟨1, by omega⟩ :=
    fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  let h02 : (⟨0, by omega⟩ : Fin N) ≠ ⟨2, by omega⟩ :=
    fun h ↦ absurd (congrArg Fin.val h) (by norm_num)
  exact (hcomm_s _ _ (hdiag_box h01 hu hui) (hdiag_box h02 hw hwi)).2

/-! ### 2. Vanishing of Bounded Steinberg Symbols over `ℝ` and `ℂ` -/

private theorem cauchy_unit_linear {φ : ℝ → ℝ}
    (hAdd : ∀ s t : ℝ, φ (s + t) = φ s + φ t)
    {M : ℝ} (_hM0 : 0 ≤ M) (hIcc : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |φ t| ≤ M) :
    ∀ t : ℝ, φ t = t * φ 1 := by
  have h0 : φ 0 = 0 := by
    have h := hAdd 0 0
    rw [add_zero] at h
    linarith
  have hneg : ∀ x : ℝ, φ (-x) = -φ x := by
    intro x
    have h := hAdd x (-x)
    rw [add_neg_cancel, h0] at h
    linarith
  have hnat_mul : ∀ (m : ℕ) (x : ℝ), φ ((m : ℝ) * x) = (m : ℝ) * φ x := by
    intro m x
    induction m with
    | zero => simp [h0]
    | succ m ih =>
        push_cast
        rw [add_mul, one_mul, hAdd, ih]
        ring
  have hint : ∀ n : ℤ, φ (n : ℝ) = (n : ℝ) * φ 1 := by
    intro n
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · simpa using hnat_mul m 1
    · push_cast
      rw [hneg, neg_mul]
      congr 1
      simpa using hnat_mul m 1
  let ψ : ℝ → ℝ := fun x ↦ φ x - x * φ 1
  have hψ_bdd : ∀ y : ℝ, |ψ y| ≤ 2 * M := by
    intro y
    have hy : y = (⌊y⌋ : ℝ) + Int.fract y := (Int.floor_add_fract y).symm
    have hψ_eq : ψ y = ψ (Int.fract y) := by
      dsimp [ψ]
      conv_lhs => rw [hy]
      rw [hAdd, hint ⌊y⌋]
      ring
    rw [hψ_eq]
    dsimp [ψ]
    have hf0 : 0 ≤ Int.fract y := Int.fract_nonneg y
    have hf1 : Int.fract y ≤ 1 := le_of_lt (Int.fract_lt_one y)
    have hb_f : |φ (Int.fract y)| ≤ M := hIcc (Int.fract y) hf0 hf1
    have hb_1 : |φ 1| ≤ M := hIcc 1 zero_le_one le_rfl
    have hmul_le : |Int.fract y * φ 1| ≤ M := by
      rw [abs_mul, abs_of_nonneg hf0]
      calc Int.fract y * |φ 1| ≤ 1 * M :=
            mul_le_mul hf1 hb_1 (abs_nonneg _) zero_le_one
        _ = M := one_mul M
    have htri := abs_sub (φ (Int.fract y)) (Int.fract y * φ 1)
    linarith
  intro t
  suffices h0_ψ : ψ t = 0 by
    dsimp [ψ] at h0_ψ
    linarith
  by_contra hne
  have hpos : 0 < |ψ t| := abs_pos.mpr hne
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * M / |ψ t|)
  have hm_gt : 2 * M < (m : ℝ) * |ψ t| := (div_lt_iff₀ hpos).mp hm
  have hψ_m : ψ ((m : ℝ) * t) = (m : ℝ) * ψ t := by
    dsimp [ψ]
    rw [hnat_mul m t]
    ring
  have hle_m : |(m : ℝ) * ψ t| ≤ 2 * M := by
    rw [← hψ_m]
    exact hψ_bdd ((m : ℝ) * t)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hle_m
  linarith

private theorem bounded_real_sym (c : ℝˣ → ℝˣ → ℝ)
    (hLeft : ∀ u v w : ℝˣ, c (u * v) w = c u w + c v w)
    (hRight : ∀ u v w : ℝˣ, c u (v * w) = c u v + c u w)
    (hStein : ∀ (a : ℝˣ) (ha : (1 : ℝ) - (a : ℝ) ≠ 0),
      c a (Units.mk0 ((1 : ℝ) - (a : ℝ)) ha) = 0)
    (hBdd : ∀ B : ℝ, 1 ≤ B → ∃ M : ℝ, 0 ≤ M ∧ ∀ u w : ℝˣ,
      |(u : ℝ)| ≤ B → |((u⁻¹ : ℝˣ) : ℝ)| ≤ B →
      |(w : ℝ)| ≤ B → |((w⁻¹ : ℝˣ) : ℝ)| ≤ B → |c u w| ≤ M) :
    ∀ u w : ℝˣ, c u w = 0 := by
  let eu : ℝ → ℝˣ := fun t ↦ Units.mk0 (Real.exp t) (Real.exp_ne_zero t)
  have heu_add : ∀ s t : ℝ, eu (s + t) = eu s * eu t := fun s t ↦
    Units.ext (Real.exp_add s t)
  have heu_inv_val : ∀ t : ℝ, (((eu t)⁻¹ : ℝˣ) : ℝ) = Real.exp (-t) := fun t ↦ by
    rw [Units.val_inv_eq_inv_val]
    exact (Real.exp_neg t).symm
  have hexp1_ge : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have heu_box : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      |(eu t : ℝ)| ≤ Real.exp 1 ∧ |(((eu t)⁻¹ : ℝˣ) : ℝ)| ≤ Real.exp 1 := by
    intro t ht0 ht1
    refine ⟨?_, ?_⟩
    · change |Real.exp t| ≤ Real.exp 1
      rw [abs_of_pos (Real.exp_pos t)]
      exact Real.exp_le_exp.mpr ht1
    · rw [heu_inv_val, abs_of_pos (Real.exp_pos (-t))]
      exact Real.exp_le_exp.mpr (by linarith)
  have hlin_l : ∀ (t : ℝ) (w : ℝˣ), c (eu t) w = t * c (eu 1) w := by
    intro t w
    let B := max (Real.exp 1) (max |(w : ℝ)| |((w⁻¹ : ℝˣ) : ℝ)|)
    have hB1 : 1 ≤ B := hexp1_ge.trans (le_max_left _ _)
    obtain ⟨M, hM0, hM⟩ := hBdd B hB1
    refine cauchy_unit_linear (φ := fun s ↦ c (eu s) w)
      (fun s1 s2 ↦ by rw [heu_add, hLeft]) hM0 (fun s hs0 hs1 ↦ ?_) t
    obtain ⟨he1, he2⟩ := heu_box s hs0 hs1
    exact hM (eu s) w (he1.trans (le_max_left _ _)) (he2.trans (le_max_left _ _))
      ((le_max_left _ _).trans (le_max_right _ _))
      ((le_max_right _ _).trans (le_max_right _ _))
  have hlin_r : ∀ s : ℝ, c (eu 1) (eu s) = s * c (eu 1) (eu 1) := by
    intro s
    obtain ⟨M, hM0, hM⟩ := hBdd (Real.exp 1) hexp1_ge
    obtain ⟨he1_1, he1_2⟩ := heu_box 1 zero_le_one le_rfl
    refine cauchy_unit_linear (φ := fun r ↦ c (eu 1) (eu r))
      (fun r1 r2 ↦ by rw [heu_add, hRight]) hM0 (fun r hr0 hr1 ↦ ?_) s
    obtain ⟨hr1_b, hr2_b⟩ := heu_box r hr0 hr1
    exact hM (eu 1) (eu r) he1_1 he1_2 hr1_b hr2_b
  have hc11 : c (eu 1) (eu 1) = 0 := by
    let t0 := Real.log (1 / 2 : ℝ)
    have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
    have hexp_t0 : Real.exp t0 = 1 / 2 := Real.exp_log hhalf_pos
    have ht0_ne : t0 ≠ 0 := by
      intro h0
      have h1 : Real.exp t0 = 1 := by rw [h0, Real.exp_zero]
      linarith
    have ha_ne : (1 : ℝ) - (eu t0 : ℝ) ≠ 0 := by
      change (1 : ℝ) - Real.exp t0 ≠ 0
      rw [hexp_t0]
      norm_num
    have hst := hStein (eu t0) ha_ne
    have hmk_eq : Units.mk0 ((1 : ℝ) - (eu t0 : ℝ)) ha_ne = eu t0 := by
      apply Units.ext
      change (1 : ℝ) - Real.exp t0 = Real.exp t0
      rw [hexp_t0]
      norm_num
    rw [hmk_eq, hlin_l t0 (eu t0), hlin_r t0] at hst
    have hprod_ne : t0 * t0 ≠ 0 := mul_ne_zero ht0_ne ht0_ne
    exact (mul_eq_zero.mp (by linarith)).resolve_left hprod_ne
  have hpos_zero : ∀ u w : ℝˣ, 0 < (u : ℝ) → 0 < (w : ℝ) → c u w = 0 := by
    intro u w hu hw
    have hu_eq : u = eu (Real.log (u : ℝ)) := Units.ext (Real.exp_log hu).symm
    have hw_eq : w = eu (Real.log (w : ℝ)) := Units.ext (Real.exp_log hw).symm
    rw [hu_eq, hw_eq, hlin_l, hlin_r, hc11, mul_zero, mul_zero]
  have hone_l : ∀ w : ℝˣ, c 1 w = 0 := fun w ↦ by
    have h := hLeft 1 1 w
    rw [mul_one] at h
    linarith
  have hneg1_l : ∀ w : ℝˣ, c (-1) w = 0 := fun w ↦ by
    have hm1 : (-1 : ℝˣ) * (-1 : ℝˣ) = 1 := Units.ext (by norm_num)
    have h := hLeft (-1) (-1) w
    rw [hm1, hone_l] at h
    linarith
  have hone_r : ∀ u : ℝˣ, c u 1 = 0 := fun u ↦ by
    have h := hRight u 1 1
    rw [mul_one] at h
    linarith
  have hneg1_r : ∀ u : ℝˣ, c u (-1) = 0 := fun u ↦ by
    have hm1 : (-1 : ℝˣ) * (-1 : ℝˣ) = 1 := Units.ext (by norm_num)
    have h := hRight u (-1) (-1)
    rw [hm1, hone_r] at h
    linarith
  intro u w
  rcases lt_trichotomy (0 : ℝ) (u : ℝ) with hu_pos | hu_eq | hu_neg
  · rcases lt_trichotomy (0 : ℝ) (w : ℝ) with hw_pos | hw_eq | hw_neg
    · exact hpos_zero u w hu_pos hw_pos
    · exact False.elim (w.ne_zero hw_eq.symm)
    · have hw_decomp : w = (-1 : ℝˣ) * (-w) := Units.ext (by simp)
      rw [hw_decomp, hRight, hneg1_r, zero_add]
      exact hpos_zero u (-w) hu_pos (by simp [hw_neg])
  · exact False.elim (u.ne_zero hu_eq.symm)
  · have hu_decomp : u = (-1 : ℝˣ) * (-u) := Units.ext (by simp)
    rw [hu_decomp, hLeft, hneg1_l, zero_add]
    rcases lt_trichotomy (0 : ℝ) (w : ℝ) with hw_pos | hw_eq | hw_neg
    · exact hpos_zero (-u) w (by simp [hu_neg]) hw_pos
    · exact False.elim (w.ne_zero hw_eq.symm)
    · have hw_decomp : w = (-1 : ℝˣ) * (-w) := Units.ext (by simp)
      rw [hw_decomp, hRight, hneg1_r, zero_add]
      exact hpos_zero (-u) (-w) (by simp [hu_neg]) (by simp [hw_neg])

/-- Every box-bounded real `2`-cocycle on `SL_N(ℝ)` (`5 ≤ N`) is a `2`-coboundary
(`\label{thm:gs-cms-factors}`). -/
theorem real_cover_split {N : ℕ} (hN : 5 ≤ N)
    {α : Matrix.SpecialLinearGroup (Fin N) ℝ × Matrix.SpecialLinearGroup (Fin N) ℝ → ℝ}
    (hα : IsCocycle (Matrix.SpecialLinearGroup (Fin N) ℝ) α)
    (hBdd : BoxBounded α) :
    IsCoboundary (Matrix.SpecialLinearGroup (Fin N) ℝ) α := by
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) ℝ) (normCocycle α)) :=
    ⟨(normCocycle_cohom hα).1⟩
  refine field_cover_split hN hα ?_
  have hSymBdd : ∀ B : ℝ, 1 ≤ B → ∃ M : ℝ, 0 ≤ M ∧ ∀ u w : ℝˣ,
      |(u : ℝ)| ≤ B → |((u⁻¹ : ℝˣ) : ℝ)| ≤ B →
      |(w : ℝ)| ≤ B → |((w⁻¹ : ℝˣ) : ℝ)| ≤ B →
      |coverSym hN (α := normCocycle α) u w| ≤ M := by
    intro B hB
    obtain ⟨M, hM0, hM⟩ := coverSym_bounded hN (α := normCocycle α) (boxBounded_norm hBdd) B hB
    refine ⟨M, hM0, fun u w hu hui hw hwi ↦ hM u w ?_ ?_ ?_ ?_⟩
    · simpa [Real.norm_eq_abs] using hu
    · simpa [Real.norm_eq_abs] using hui
    · simpa [Real.norm_eq_abs] using hw
    · simpa [Real.norm_eq_abs] using hwi
  exact bounded_real_sym (coverSym hN (α := normCocycle α))
    (coverSym_left hN) (coverSym_right hN) (coverSym_steinberg hN) hSymBdd

/-- Every box-bounded real `2`-cocycle on `SL_N(ℂ)` (`5 ≤ N`) is a `2`-coboundary
(`\label{thm:gs-cms-factors}`). -/
theorem complex_cover_split {N : ℕ} (hN : 5 ≤ N)
    {α : Matrix.SpecialLinearGroup (Fin N) ℂ × Matrix.SpecialLinearGroup (Fin N) ℂ → ℝ}
    (hα : IsCocycle (Matrix.SpecialLinearGroup (Fin N) ℂ) α)
    (hBdd : BoxBounded α) :
    IsCoboundary (Matrix.SpecialLinearGroup (Fin N) ℂ) α := by
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) ℂ) (normCocycle α)) :=
    ⟨(normCocycle_cohom hα).1⟩
  refine field_cover_split hN hα ?_
  let c := coverSym hN (α := normCocycle α)
  let ι : ℝˣ →* ℂˣ := Units.map Complex.ofRealHom.toMonoidHom
  have hBddC := coverSym_bounded hN (α := normCocycle α) (boxBounded_norm hBdd)
  have hreal : ∀ u w : ℝˣ, c (ι u) (ι w) = 0 := by
    refine bounded_real_sym (fun u w ↦ c (ι u) (ι w))
      (fun u v w ↦ by
        rw [map_mul]
        exact coverSym_left hN (ι u) (ι v) (ι w))
      (fun u v w ↦ by
        rw [map_mul]
        exact coverSym_right hN (ι u) (ι v) (ι w))
      (fun a ha ↦ ?_) (fun B hB ↦ ?_)
    · have haC : (1 : ℂ) - ((ι a : ℂˣ) : ℂ) ≠ 0 := by
        change (1 : ℂ) - ((a : ℝ) : ℂ) ≠ 0
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        exact Complex.ofReal_ne_zero.mpr ha
      have hmk : ι (Units.mk0 ((1 : ℝ) - (a : ℝ)) ha) =
          Units.mk0 ((1 : ℂ) - ((ι a : ℂˣ) : ℂ)) haC := by
        apply Units.ext
        simp [ι]
      rw [hmk]
      exact coverSym_steinberg hN (ι a) haC
    · obtain ⟨M, hM0, hM⟩ := hBddC B hB
      refine ⟨M, hM0, fun u w hu hui hw hwi ↦ hM (ι u) (ι w) ?_ ?_ ?_ ?_⟩
      · simpa [ι, Complex.norm_real] using hu
      · have hinv : ((ι u)⁻¹ : ℂˣ) = ι (u⁻¹) := (map_inv ι u).symm
        rw [hinv]
        simpa [ι, Complex.norm_real] using hui
      · simpa [ι, Complex.norm_real] using hw
      · have hinv : ((ι w)⁻¹ : ℂˣ) = ι (w⁻¹) := (map_inv ι w).symm
        rw [hinv]
        simpa [ι, Complex.norm_real] using hwi
  have hcircle_l : ∀ (ζ w : ℂˣ), ‖(ζ : ℂ)‖ = 1 → c ζ w = 0 := by
    intro ζ w hζ
    let B := max 1 (max ‖(w : ℂ)‖ ‖((w⁻¹ : ℂˣ) : ℂ)‖)
    have hB1 : 1 ≤ B := le_max_left _ _
    obtain ⟨M, _, hM⟩ := hBddC B hB1
    have hpow : ∀ m : ℕ, c (ζ ^ m) w = (m : ℝ) * c ζ w := by
      intro m
      induction m with
      | zero =>
          rw [pow_zero, Nat.cast_zero, zero_mul]
          have h := coverSym_left hN (α := normCocycle α) 1 1 w
          rw [mul_one] at h
          dsimp [c]
          linarith
      | succ m ih =>
          rw [pow_succ']
          have hstep : c (ζ * ζ ^ m) w = c ζ w + c (ζ ^ m) w :=
            coverSym_left hN ζ (ζ ^ m) w
          rw [hstep, ih]
          push_cast
          ring
    by_contra hne
    have hpos : 0 < |c ζ w| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (M / |c ζ w|)
    have hm_gt : M < (m : ℝ) * |c ζ w| := (div_lt_iff₀ hpos).mp hm
    have hle_m : |c (ζ ^ m) w| ≤ M := by
      refine hM (ζ ^ m) w ?_ ?_
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _))
      · rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow]
        exact hB1
      · rw [← zpow_natCast, ← zpow_neg, Units.val_zpow_eq_zpow_val, norm_zpow, hζ, one_zpow]
        exact hB1
    rw [hpow m, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hle_m
    linarith
  have hcircle_r : ∀ (z ζ : ℂˣ), ‖(ζ : ℂ)‖ = 1 → c z ζ = 0 := by
    intro z ζ hζ
    let B := max 1 (max ‖(z : ℂ)‖ ‖((z⁻¹ : ℂˣ) : ℂ)‖)
    have hB1 : 1 ≤ B := le_max_left _ _
    obtain ⟨M, _, hM⟩ := hBddC B hB1
    have hpow : ∀ m : ℕ, c z (ζ ^ m) = (m : ℝ) * c z ζ := by
      intro m
      induction m with
      | zero =>
          rw [pow_zero, Nat.cast_zero, zero_mul]
          have h := coverSym_right hN (α := normCocycle α) z 1 1
          rw [mul_one] at h
          dsimp [c]
          linarith
      | succ m ih =>
          rw [pow_succ']
          have hstep : c z (ζ * ζ ^ m) = c z ζ + c z (ζ ^ m) :=
            coverSym_right hN z ζ (ζ ^ m)
          rw [hstep, ih]
          push_cast
          ring
    by_contra hne
    have hpos : 0 < |c z ζ| := abs_pos.mpr hne
    obtain ⟨m, hm⟩ := exists_nat_gt (M / |c z ζ|)
    have hm_gt : M < (m : ℝ) * |c z ζ| := (div_lt_iff₀ hpos).mp hm
    have hle_m : |c z (ζ ^ m)| ≤ M := by
      refine hM z (ζ ^ m)
        ((le_max_left _ _).trans (le_max_right _ _))
        ((le_max_right _ _).trans (le_max_right _ _)) ?_ ?_
      · rw [Units.val_pow_eq_pow_val, norm_pow, hζ, one_pow]
        exact hB1
      · rw [← zpow_natCast, ← zpow_neg, Units.val_zpow_eq_zpow_val, norm_zpow, hζ, one_zpow]
        exact hB1
    rw [hpow m, abs_mul, abs_of_nonneg (Nat.cast_nonneg m)] at hle_m
    linarith
  intro z w
  let rz : ℝˣ := Units.mk0 ‖(z : ℂ)‖ (norm_ne_zero_iff.mpr z.ne_zero)
  let rw_u : ℝˣ := Units.mk0 ‖(w : ℂ)‖ (norm_ne_zero_iff.mpr w.ne_zero)
  let ζz : ℂˣ := z * (ι rz)⁻¹
  let ζw : ℂˣ := w * (ι rw_u)⁻¹
  have hζz : ‖(ζz : ℂ)‖ = 1 := by
    have hval : (ζz : ℂ) = (z : ℂ) * ((‖(z : ℂ)‖ : ℂ))⁻¹ := by
      change ((z * (ι rz)⁻¹ : ℂˣ) : ℂ) = _
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    rw [hval, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr z.ne_zero)
  have hζw : ‖(ζw : ℂ)‖ = 1 := by
    have hval : (ζw : ℂ) = (w : ℂ) * ((‖(w : ℂ)‖ : ℂ))⁻¹ := by
      change ((w * (ι rw_u)⁻¹ : ℂˣ) : ℂ) = _
      rw [Units.val_mul, Units.val_inv_eq_inv_val]
      rfl
    rw [hval, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr w.ne_zero)
  have hz_eq : z = ι rz * ζz := by
    dsimp [ζz]
    rw [mul_comm, inv_mul_cancel_right]
  have hw_eq : w = ι rw_u * ζw := by
    dsimp [ζw]
    rw [mul_comm, inv_mul_cancel_right]
  change coverSym hN (α := normCocycle α) z w = 0
  have hreal' : ∀ u v : ℝˣ, coverSym hN (α := normCocycle α) (ι u) (ι v) = 0 := hreal
  have hcl' : ∀ (ζ u : ℂˣ), ‖(ζ : ℂ)‖ = 1 → coverSym hN (α := normCocycle α) ζ u = 0 := hcircle_l
  have hcr' : ∀ (u ζ : ℂˣ), ‖(ζ : ℂ)‖ = 1 → coverSym hN (α := normCocycle α) u ζ = 0 := hcircle_r
  rw [hz_eq, hw_eq, coverSym_left hN, coverSym_right hN (ι rz), coverSym_right hN ζz,
    hreal' rz rw_u, hcr' (ι rz) ζw hζw, hcl' ζz (ι rw_u) hζz, hcl' ζz ζw hζz]
  ring

/-! ### 3. Commutator Generation and Finite Archimedean Product Splitting -/

private def CommGen (G : Type*) [Group G] : Prop :=
  Subgroup.closure {g : G | ∃ x y : G, g = ⁅x, y⁆} = ⊤

private theorem commGen_sl {N : ℕ} (hN : 5 ≤ N) (K : Type u) [Field K] :
    CommGen (Matrix.SpecialLinearGroup (Fin N) K) := by
  have hnorm0 : NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) 0 :=
    ⟨isCocycle_zero _, rfl⟩
  let _ : Fact (NormCocycle (Matrix.SpecialLinearGroup (Fin N) K) 0) := ⟨hnorm0⟩
  let ψ : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) 0 →* Multiplicative ℝ :=
    { toFun := fun z ↦ Multiplicative.ofAdd z.fiber
      map_one' := rfl
      map_mul' := fun x y ↦ congrArg Multiplicative.ofAdd (add_zero _) }
  have hfib0 : ∀ a b : CentralCover (Matrix.SpecialLinearGroup (Fin N) K) 0,
      (⁅a, b⁆).fiber = 0 := fun a b ↦ by
    change Multiplicative.toAdd (ψ ⁅a, b⁆) = 0
    rw [map_commutatorElement, commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)]
    rfl
  rw [CommGen, eq_top_iff]
  intro g _
  obtain ⟨⟨z, hz⟩, rfl⟩ :=
    (elemCover_bij (N := N) hN (α := 0) (fun _ _ ↦ hfib0 _ _)).2 g
  let C := Subgroup.closure
    {x : Matrix.SpecialLinearGroup (Fin N) K |
      ∃ a b : Matrix.SpecialLinearGroup (Fin N) K, x = ⁅a, b⁆}
  have hle : elemCover hN (α := 0) ≤ C.comap (coverBase (α := 0)) := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨i, j, hij, r, rfl⟩
    change (liftGen hN (α := 0) hij r).base ∈ C
    rw [liftGen_base]
    let m := thirdIdx (by omega : 3 ≤ N) i j
    have hm := thirdIdx_ne (by omega : 3 ≤ N) i j
    have hch : slTransvec hij r = ⁅slTransvec hm.1.symm (1 : K), slTransvec hm.2 r⁆ := by
      have h := congrArg (coverBase (α := 0))
        (liftGen_chain (α := 0) hN hm.1.symm hm.2 hij (1 : K) r)
      rw [one_mul, map_commutatorElement] at h
      simpa [liftGen_base] using h.symm
    exact Subgroup.subset_closure ⟨_, _, hch⟩
  exact hle hz

private theorem commGen_equiv {G : Type*} {H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : CommGen G) : CommGen H := by
  rw [CommGen, eq_top_iff]
  intro h _
  let C := Subgroup.closure {x : H | ∃ a b : H, x = ⁅a, b⁆}
  have hsub : Subgroup.closure {g : G | ∃ x y : G, g = ⁅x, y⁆} ≤ C.comap e.toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨x, y, rfl⟩
    change e ⁅x, y⁆ ∈ C
    rw [map_commutatorElement]
    exact Subgroup.subset_closure ⟨e x, e y, rfl⟩
  have hmem : e.symm h ∈ (⊤ : Subgroup G) := Subgroup.mem_top _
  rw [← hG] at hmem
  have himg : e (e.symm h) ∈ C := hsub hmem
  simpa using himg

private theorem commGen_prod {A : Type*} {B : Type*} [Group A] [Group B]
    (hA : CommGen A) (hB : CommGen B) : CommGen (A × B) := by
  rw [CommGen, eq_top_iff]
  rintro ⟨a, b⟩ _
  let C := Subgroup.closure {z : A × B | ∃ x y : A × B, z = ⁅x, y⁆}
  have ha_mem : (a, (1 : B)) ∈ C := by
    have hsub : Subgroup.closure {g : A | ∃ x y : A, g = ⁅x, y⁆} ≤
        C.comap (MonoidHom.inl A B) := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, rfl⟩
      change MonoidHom.inl A B ⁅x, y⁆ ∈ C
      rw [map_commutatorElement]
      exact Subgroup.subset_closure ⟨(x, 1), (y, 1), rfl⟩
    have hm : a ∈ (⊤ : Subgroup A) := Subgroup.mem_top a
    rw [← hA] at hm
    exact hsub hm
  have hb_mem : ((1 : A), b) ∈ C := by
    have hsub : Subgroup.closure {g : B | ∃ x y : B, g = ⁅x, y⁆} ≤
        C.comap (MonoidHom.inr A B) := by
      refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, rfl⟩
      change MonoidHom.inr A B ⁅x, y⁆ ∈ C
      rw [map_commutatorElement]
      exact Subgroup.subset_closure ⟨(1, x), (1, y), rfl⟩
    have hm : b ∈ (⊤ : Subgroup B) := Subgroup.mem_top b
    rw [← hB] at hm
    exact hsub hm
  have hprod : (a, b) = (a, (1 : B)) * ((1 : A), b) := by simp
  rw [hprod]
  exact C.mul_mem ha_mem hb_mem

private theorem prod_coboundary {A : Type*} {B : Type*} [Group A] [Group B]
    (hA : CommGen A) {α : (A × B) × (A × B) → ℝ} (hα : IsCocycle (A × B) α)
    (hcobA : IsCoboundary A (fun p ↦ α (MonoidHom.inl A B p.1, MonoidHom.inl A B p.2)))
    (hcobB : IsCoboundary B (fun p ↦ α (MonoidHom.inr A B p.1, MonoidHom.inr A B p.2))) :
    IsCoboundary (A × B) α := by
  let α' := normCocycle α
  have hnorm : NormCocycle (A × B) α' := (normCocycle_cohom hα).1
  let _ : Fact (NormCocycle (A × B) α') := ⟨hnorm⟩
  obtain ⟨fA, hfA⟩ := hcobA
  obtain ⟨fB, hfB⟩ := hcobB
  let φA : A → ℝ := fun a ↦ fA a - α (1, 1)
  let φB : B → ℝ := fun b ↦ fB b - α (1, 1)
  have hα'_A : ∀ a₁ a₂ : A, α' ((a₁, 1), (a₂, 1)) = φA a₂ - φA (a₁ * a₂) + φA a₁ := by
    intro a₁ a₂
    have heq := congrFun hfA (a₁, a₂)
    change α ((a₁, 1), (a₂, 1)) = fA a₂ - fA (a₁ * a₂) + fA a₁ at heq
    change α ((a₁, 1), (a₂, 1)) - α (1, 1) =
      (fA a₂ - α (1, 1)) - (fA (a₁ * a₂) - α (1, 1)) + (fA a₁ - α (1, 1))
    linarith
  have hα'_B : ∀ b₁ b₂ : B, α' ((1, b₁), (1, b₂)) = φB b₂ - φB (b₁ * b₂) + φB b₁ := by
    intro b₁ b₂
    have heq := congrFun hfB (b₁, b₂)
    change α ((1, b₁), (1, b₂)) = fB b₂ - fB (b₁ * b₂) + fB b₁ at heq
    change α ((1, b₁), (1, b₂)) - α (1, 1) =
      (fB b₂ - α (1, 1)) - (fB (b₁ * b₂) - α (1, 1)) + (fB b₁ - α (1, 1))
    linarith
  have hφA_1 : φA 1 = 0 := by
    have h0 := hα'_A 1 1
    rw [mul_one] at h0
    have hnorm0 : α' ((1, 1), (1, 1)) = 0 := hnorm.2
    linarith
  have hφB_1 : φB 1 = 0 := by
    have h0 := hα'_B 1 1
    rw [mul_one] at h0
    have hnorm0 : α' ((1, 1), (1, 1)) = 0 := hnorm.2
    linarith
  let σ₁ : A →* CentralCover (A × B) α' :=
    { toFun := fun a ↦ ⟨(a, 1), -φA a⟩
      map_one' := CentralCover.ext rfl (by
        rw [hφA_1, neg_zero]
        rfl)
      map_mul' := fun a₁ a₂ ↦ CentralCover.ext (Prod.ext rfl (mul_one 1).symm) (by
        change -φA (a₁ * a₂) = -φA a₁ + -φA a₂ + α' ((a₁, 1), (a₂, 1))
        rw [hα'_A a₁ a₂]
        ring) }
  let σ₂ : B →* CentralCover (A × B) α' :=
    { toFun := fun b ↦ ⟨(1, b), -φB b⟩
      map_one' := CentralCover.ext rfl (by
        rw [hφB_1, neg_zero]
        rfl)
      map_mul' := fun b₁ b₂ ↦ CentralCover.ext (Prod.ext (mul_one 1).symm rfl) (by
        change -φB (b₁ * b₂) = -φB b₁ + -φB b₂ + α' ((1, b₁), (1, b₂))
        rw [hα'_B b₁ b₂]
        ring) }
  have hcomm_all : ∀ (a : A) (b : B), Commute (σ₁ a) (σ₂ b) := by
    intro a b
    let Cb : Subgroup A :=
      { carrier := {x : A | Commute (σ₁ x) (σ₂ b)}
        one_mem' := by
          change Commute (σ₁ 1) (σ₂ b)
          rw [map_one]
          exact Commute.one_left _
        mul_mem' := fun {x y} hx hy ↦ by
          change Commute (σ₁ (x * y)) (σ₂ b)
          rw [map_mul]
          exact hx.mul_left hy
        inv_mem' := fun {x} hx ↦ by
          change Commute (σ₁ x⁻¹) (σ₂ b)
          rw [map_inv]
          exact hx.inv_left }
    have hsub : Subgroup.closure {g : A | ∃ x y : A, g = ⁅x, y⁆} ≤ Cb := by
      refine (Subgroup.closure_le Cb).mpr ?_
      rintro _ ⟨x, y, rfl⟩
      change Commute (σ₁ ⁅x, y⁆) (σ₂ b)
      rw [map_commutatorElement, comm_eq_lift]
      have hb1 : ∀ u : A, Commute (σ₁ u).base (σ₂ b).base :=
        fun u ↦ show (σ₁ u).base * (σ₂ b).base = (σ₂ b).base * (σ₁ u).base from
          Prod.ext ((mul_one u).trans (one_mul u).symm) ((one_mul b).trans (mul_one b).symm)
      exact comm_of_base (hb1 x) (hb1 y)
    have hm : a ∈ (⊤ : Subgroup A) := Subgroup.mem_top a
    rw [← hA] at hm
    exact hsub hm
  let σ : A × B →* CentralCover (A × B) α' :=
    { toFun := fun p ↦ σ₁ p.1 * σ₂ p.2
      map_one' := by simp
      map_mul' := fun p q ↦ by
        change σ₁ (p.1 * q.1) * σ₂ (p.2 * q.2) = (σ₁ p.1 * σ₂ p.2) * (σ₁ q.1 * σ₂ q.2)
        rw [map_mul, map_mul]
        calc (σ₁ p.1 * σ₁ q.1) * (σ₂ p.2 * σ₂ q.2)
            = σ₁ p.1 * (σ₁ q.1 * σ₂ p.2) * σ₂ q.2 := by group
          _ = σ₁ p.1 * (σ₂ p.2 * σ₁ q.1) * σ₂ q.2 := by rw [(hcomm_all q.1 p.2).eq]
          _ = (σ₁ p.1 * σ₂ p.2) * (σ₁ q.1 * σ₂ q.2) := by group }
  have hsec : ∀ p : A × B, (σ p).base = p := fun ⟨a, b⟩ ↦ by
    change (a, (1 : B)) * ((1 : A), b) = (a, b)
    simp
  exact coboundary_of_cohom (normCocycle_cohom hα).2 (coboundary_of_section σ hsec)

private theorem equiv_coboundary {G : Type*} {H : Type*} [Group G] [Group H]
    (e : G ≃* H) {α : G × G → ℝ}
    (hcob : IsCoboundary H (fun p ↦ α (e.symm p.1, e.symm p.2))) :
    IsCoboundary G α := by
  have hpull := isCoboundary_pullback e.toMonoidHom hcob
  have heq :
      (fun p : G × G ↦
        α (e.symm (e.toMonoidHom p.1, e.toMonoidHom p.2).1,
          e.symm (e.toMonoidHom p.1, e.toMonoidHom p.2).2)) = α :=
    funext fun ⟨g, h⟩ ↦ by simp
  rwa [heq] at hpull

private def finConsEquiv (n : ℕ) (H : Type*) [Group H] :
    (H × (Fin n → H)) ≃* (Fin (n + 1) → H) where
  toFun p := Fin.cons p.1 p.2
  invFun f := (f 0, Fin.tail f)
  left_inv := fun ⟨h, f⟩ ↦ by simp
  right_inv f := Fin.cons_self_tail f
  map_mul' := fun ⟨h₁, f₁⟩ ⟨h₂, f₂⟩ ↦ by
    funext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp

private theorem fin_pi_split {N : ℕ} (hN : 5 ≤ N) {K : Type u} [NormedField K]
    (hFactor : ∀ α : Matrix.SpecialLinearGroup (Fin N) K ×
        Matrix.SpecialLinearGroup (Fin N) K → ℝ,
      IsCocycle (Matrix.SpecialLinearGroup (Fin N) K) α → BoxBounded α →
      IsCoboundary (Matrix.SpecialLinearGroup (Fin N) K) α)
    (n : ℕ) :
    CommGen (Fin n → Matrix.SpecialLinearGroup (Fin N) K) ∧
      ∀ α : (Fin n → Matrix.SpecialLinearGroup (Fin N) K) ×
          (Fin n → Matrix.SpecialLinearGroup (Fin N) K) → ℝ,
        IsCocycle (Fin n → Matrix.SpecialLinearGroup (Fin N) K) α →
        (∀ R : ℝ, 1 ≤ R → ∃ M : ℝ, 0 ≤ M ∧
          ∀ x y : Fin n → Matrix.SpecialLinearGroup (Fin N) K,
            (∀ i, InMatBox R (x i)) → (∀ i, InMatBox R (y i)) → |α (x, y)| ≤ M) →
        IsCoboundary (Fin n → Matrix.SpecialLinearGroup (Fin N) K) α := by
  induction n with
  | zero =>
      refine ⟨?_, fun α hα _ ↦ ?_⟩
      · rw [CommGen, eq_top_iff]
        intro f _
        have hf1 : f = 1 := Subsingleton.elim f 1
        rw [hf1]
        exact (Subgroup.closure _).one_mem
      · refine ⟨fun _ ↦ α (1, 1), ?_⟩
        funext ⟨x, y⟩
        have hx : x = 1 := Subsingleton.elim x 1
        have hy : y = 1 := Subsingleton.elim y 1
        rw [hx, hy]
        change α (1, 1) = α (1, 1) - α (1, 1) + α (1, 1)
        ring
  | succ n ih =>
      let e := finConsEquiv n (Matrix.SpecialLinearGroup (Fin N) K)
      refine ⟨commGen_equiv e (commGen_prod (commGen_sl hN K) ih.1), fun α hα hBdd ↦ ?_⟩
      refine equiv_coboundary e.symm ?_
      have he_symm_symm : ∀ p, e.symm.symm p = e p := fun _ ↦ rfl
      let β := fun p : (Matrix.SpecialLinearGroup (Fin N) K ×
            (Fin n → Matrix.SpecialLinearGroup (Fin N) K)) ×
          (Matrix.SpecialLinearGroup (Fin N) K ×
            (Fin n → Matrix.SpecialLinearGroup (Fin N) K)) ↦
        α (e p.1, e p.2)
      have hβ : IsCocycle _ β := isCocycle_pullback e.toMonoidHom hα
      refine prod_coboundary (commGen_sl hN K) hβ (hFactor _ ?_ ?_) (ih.2 _ ?_ ?_)
      · exact isCocycle_pullback (MonoidHom.inl _ _) hβ
      · intro R hR
        obtain ⟨M, hM0, hM⟩ := hBdd R hR
        refine ⟨M, hM0, fun g h hg hh ↦ hM (e (g, 1)) (e (h, 1)) ?_ ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [e, finConsEquiv] using hg
          · intro j
            simpa [e, finConsEquiv] using inMatBox_one hR
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [e, finConsEquiv] using hh
          · intro j
            simpa [e, finConsEquiv] using inMatBox_one hR
      · exact isCocycle_pullback (MonoidHom.inr _ _) hβ
      · intro R hR
        obtain ⟨M, hM0, hM⟩ := hBdd R hR
        refine ⟨M, hM0, fun x y hx hy ↦ hM (e (1, x)) (e (1, y)) ?_ ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [e, finConsEquiv] using inMatBox_one hR
          · intro j
            simpa [e, finConsEquiv] using hx j
        · intro i
          refine Fin.cases ?_ ?_ i
          · simpa [e, finConsEquiv] using inMatBox_one hR
          · intro j
            simpa [e, finConsEquiv] using hy j

private def piIndexEquiv {I J : Type*} (e : I ≃ J) (H : Type*) [Group H] :
    (J → H) ≃* (I → H) where
  toFun f i := f (e i)
  invFun g j := g (e.symm j)
  left_inv f := by
    funext j
    simp
  right_inv g := by
    funext i
    simp
  map_mul' _ _ := rfl

/-- Every `ArchBoxBounded` real `2`-cocycle on `(I₁ → SL_N(ℝ)) × (I₂ → SL_N(ℂ))` (`5 ≤ N`,
`[Finite I₁] [Finite I₂]`) is a `2`-coboundary (`\label{thm:gs-cms-prod}`). -/
theorem arch_prod_split {N : ℕ} (hN : 5 ≤ N) {I₁ : Type u} {I₂ : Type v}
    [Finite I₁] [Finite I₂]
    {α : ((I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
          (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ)) ×
        ((I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
          (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ)) → ℝ}
    (hα : IsCocycle ((I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ)) α)
    (hBdd : ArchBoxBounded α) :
    IsCoboundary ((I₁ → Matrix.SpecialLinearGroup (Fin N) ℝ) ×
      (I₂ → Matrix.SpecialLinearGroup (Fin N) ℂ)) α := by
  let _ : Fintype I₁ := Fintype.ofFinite I₁
  let _ : Fintype I₂ := Fintype.ofFinite I₂
  let e₁ := piIndexEquiv (Fintype.equivFin I₁) (Matrix.SpecialLinearGroup (Fin N) ℝ)
  let e₂ := piIndexEquiv (Fintype.equivFin I₂) (Matrix.SpecialLinearGroup (Fin N) ℂ)
  obtain ⟨hCG₁, hSplit₁⟩ := fin_pi_split hN (fun _ ↦ real_cover_split hN) (Fintype.card I₁)
  obtain ⟨_, hSplit₂⟩ := fin_pi_split hN (fun _ ↦ complex_cover_split hN) (Fintype.card I₂)
  refine prod_coboundary (commGen_equiv e₁ hCG₁) hα ?_ ?_
  · refine equiv_coboundary e₁.symm ?_
    refine hSplit₁ _
      (isCocycle_pullback ((MonoidHom.inl _ _).comp e₁.toMonoidHom) hα) ?_
    intro R hR
    obtain ⟨M, hM0, hM⟩ := hBdd R hR
    refine ⟨M, hM0, fun x y hx hy ↦
      hM (e₁ x, 1) (e₁ y, 1) (fun i ↦ hx _) (fun _ ↦ inMatBox_one hR)
        (fun i ↦ hy _) (fun _ ↦ inMatBox_one hR)⟩
  · refine equiv_coboundary e₂.symm ?_
    refine hSplit₂ _
      (isCocycle_pullback ((MonoidHom.inr _ _).comp e₂.toMonoidHom) hα) ?_
    intro R hR
    obtain ⟨M, hM0, hM⟩ := hBdd R hR
    refine ⟨M, hM0, fun x y hx hy ↦
      hM (1, e₂ x) (1, e₂ y) (fun _ ↦ inMatBox_one hR) (fun j ↦ hx _)
        (fun _ ↦ inMatBox_one hR) (fun j ↦ hy _)⟩

/-! ### 4. Ground Realization at Rank `5` -/

/-- Ground witness exercising `BoxBounded`, `ArchBoxBounded`, and `arch_prod_split` at rank `5`
(`\label{prop:gs-cms-ground}`). -/
theorem ground_moore_split :
    BoxBounded (0 : Matrix.SpecialLinearGroup (Fin 5) ℝ ×
      Matrix.SpecialLinearGroup (Fin 5) ℝ → ℝ) ∧
    ArchBoxBounded (0 : ((Unit → Matrix.SpecialLinearGroup (Fin 5) ℝ) ×
      (Unit → Matrix.SpecialLinearGroup (Fin 5) ℂ)) ×
      ((Unit → Matrix.SpecialLinearGroup (Fin 5) ℝ) ×
        (Unit → Matrix.SpecialLinearGroup (Fin 5) ℂ)) → ℝ) ∧
    IsCoboundary ((Unit → Matrix.SpecialLinearGroup (Fin 5) ℝ) ×
      (Unit → Matrix.SpecialLinearGroup (Fin 5) ℂ)) 0 := by
  have hb1 : BoxBounded (0 : Matrix.SpecialLinearGroup (Fin 5) ℝ ×
      Matrix.SpecialLinearGroup (Fin 5) ℝ → ℝ) :=
    fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ ↦ by simp⟩
  have hb2 : ArchBoxBounded (0 : ((Unit → Matrix.SpecialLinearGroup (Fin 5) ℝ) ×
      (Unit → Matrix.SpecialLinearGroup (Fin 5) ℂ)) ×
      ((Unit → Matrix.SpecialLinearGroup (Fin 5) ℝ) ×
        (Unit → Matrix.SpecialLinearGroup (Fin 5) ℂ)) → ℝ) :=
    fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ ↦ by simp⟩
  exact ⟨hb1, hb2, arch_prod_split (N := 5) le_rfl (isCocycle_zero _) hb2⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.ContinuousMooreSplit

end
