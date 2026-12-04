/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameBlowup
public import PaperLib.Algebra.KTheory.HomologicalStability.UnimodularFrameAcyclicity

/-!
# High Acyclicity of the Split Unimodular Frame Complex

Following R. M. Charney (*Invent. Math.* **56** (1980), 1–17 and *J. Pure Appl. Algebra* **19**
(1980), 107–129) and W. van der Kallen (*Invent. Math.* **60** (1980), 269–295), this module
proves unconditional high acyclicity of the augmented split unimodular frame complex
`splitFrameChainComplex R N` over every commutative ring `R` satisfying Bass stable range
`Ring.HasStableRange 2 R` (in particular every Dedekind domain and every ring of integers `𝓞 F`),
with exact linear slope `2` (`H_k(splitFrameChainComplex R N) = 0` whenever `2 * k + 1 ≤ N`, i.e.
reduced simplicial homology `H̃_p(S_•(R^N)) = 0` for `2 * p + 3 ≤ N`) under standard Lean axioms
(`[propext, Classical.choice, Quot.sound]`).

## Main results

* `splitFrameBoundary_surjective_zero`: surjectivity of the augmentation `∂_0` for `1 ≤ N`.
* `ker_splitFrameBoundary_eq_range`: exactness `ker(∂_p) = range(∂_{p+1})` for all
  `2 * p + 3 ≤ N` over any ring with `Ring.HasStableRange 2 R`.
* `isZero_splitFrameChainComplex_homology`: categorical vanishing
  `Limits.IsZero ((splitFrameChainComplex R N).homology k)` for `2 * k + 1 ≤ N`.
* `isZero_splitFrameChainComplex_homology_dedekind`: specialization to arbitrary Dedekind domains
  `R` and rings of integers `𝓞 F`.
* `splitFrameAcyclicity_ground_int_rat_gaussian`: concrete ground and sharpness verification over
  `ℤ`, `ℚ`, and `GaussianInt`.

## References

* R. M. Charney, *Homology stability for $\mathrm{GL}_n$ of a Dedekind domain*, Invent. Math. **56**
  (1980), 1–17.
* R. M. Charney, *On a theorem of Vogtmann*, J. Pure Appl. Algebra **19** (1980), 107–129.
* W. van der Kallen, *Homology stability for linear groups*, Invent. Math. **60** (1980), 269–295.
-/

public noncomputable section

open CategoryTheory Matrix
open PaperLib.Algebra.KTheory.HomologyStability (hasStableRange_two_of_isDedekindDomain)
open PaperLib.Algebra.KTheory.SuslinLinearStability (IsUnimodularFrame UnimodularFrame)
open PaperLib.NumberTheory.Iwasawa.SouleChernStability.UnimodularFrameAcyclic
  (stdFrame frameAct exists_elementary_act_eq_stdFrame)
open PaperLib.Algebra.KTheory.KaroubiComparison.SplitFrameStability
  (SplitUnimodularFrame)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameComplex
  (emptySplitFrame splitFrameFace splitFrameFace_cols splitFrameFace_rows splitFrameBoundary
    splitFrameBoundary_single splitFrameBoundary_comp_boundary splitFrameAugment
    splitFrameZeroChainEquiv splitFrameAugment_eq_zeroEquiv_comp_boundary splitFrameBoundaryRep
    splitFrameChainComplex tailStdSplitFrame exists_gl_splitFrameAct_eq_tailStdSplitFrame
    splitFrame_rank_two_not_acyclic)
open PaperLib.Algebra.KTheory.HomologicalStability.TupleComplexFiltration
  (TupleComplex TSimplex tFace tFace_val tBoundary tBoundary_single tBoundary_comp_tBoundary TExact
    tExact_zero_of_nonempty tExact_of_simplexRetract goodSub tExact_mod_good)
open PaperLib.Algebra.KTheory.HomologicalStability.UnimodularFrameAcyclicity
  (unimodularTupleComplex unimodularFrame_acyclic)
open PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameBlowup
  (splitTupleComplex splitTupleEquiv splitTuple_boundary_comm splitFrame_connected_rank_three
    splitBlowupComplex splitBlowupComplex_leftLink_tExact splitBlowupComplex_tExact)
open scoped BigOperators Matrix NumberField

namespace PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity

universe u

/-! ### 1. Dot-Product and Matrix-Action Helpers -/

private theorem dotProduct_gl_act {N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    (r c : Fin N → R) : ((g⁻¹).val.transpose *ᵥ r) ⬝ᵥ (g.val *ᵥ c) = r ⬝ᵥ c := by
  rw [Matrix.mulVec_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Units.inv_mul,
    Matrix.vecMul_one]

private theorem dotProduct_cast_add {a b N : ℕ} {R : Type u} [CommRing R] (h : a + b = N)
    (r c : Fin N → R) :
    r ⬝ᵥ c = (fun i : Fin a ↦ r (Fin.cast h (Fin.castAdd b i))) ⬝ᵥ
        (fun i : Fin a ↦ c (Fin.cast h (Fin.castAdd b i))) +
      (fun j : Fin b ↦ r (Fin.cast h (Fin.natAdd a j))) ⬝ᵥ
        (fun j : Fin b ↦ c (Fin.cast h (Fin.natAdd a j))) := by
  subst h
  rw [dotProduct, dotProduct, dotProduct, Fin.sum_univ_add]
  rfl

private theorem dotProduct_addCases_cast {a b N : ℕ} {R : Type u} [CommRing R] (h : a + b = N)
    (u₁ u₂ : Fin a → R) (v₁ v₂ : Fin b → R) :
    ((Fin.addCases u₁ v₁ : Fin (a + b) → R) ∘ Fin.cast h.symm) ⬝ᵥ
        ((Fin.addCases u₂ v₂ : Fin (a + b) → R) ∘ Fin.cast h.symm) =
      u₁ ⬝ᵥ u₂ + v₁ ⬝ᵥ v₂ := by
  rw [dotProduct_cast_add h]
  simp

private theorem addCases_proj_eq {a b N : ℕ} {R : Type u} (h : a + b = N) (x : Fin N → R) :
    ((Fin.addCases (fun i : Fin a ↦ x (Fin.cast h (Fin.castAdd b i)))
      (fun j : Fin b ↦ x (Fin.cast h (Fin.natAdd a j))) : Fin (a + b) → R) ∘ Fin.cast h.symm) =
      x := by
  subst h
  ext m
  refine Fin.addCases (fun i ↦ by simp) (fun j ↦ by simp) m

private theorem isUnimodularFrame_actGL {d N : ℕ} {R : Type u} [CommRing R] (g : GL (Fin N) R)
    {v : Fin d → Fin N → R} (hv : IsUnimodularFrame v) :
    IsUnimodularFrame (fun a ↦ g.val *ᵥ v a) := by
  obtain ⟨w, hw⟩ := hv
  refine ⟨fun a ↦ (g⁻¹).val.transpose *ᵥ w a, fun a b ↦ ?_⟩
  change ((g⁻¹).val.transpose *ᵥ w a) ⬝ᵥ (g.val *ᵥ v b) = _
  rw [dotProduct_gl_act g]
  exact hw a b

/-! ### 2. Split-vs-Unimodular Bicomplex and Fiber Exactness -/

private structure SplitUnimBisimplex (R : Type u) [CommRing R] (N r s : ℕ) where
  sf : SplitUnimodularFrame r N R
  uf : Fin s → Fin N → R
  orth : ∀ (a : Fin r) (b : Fin s), sf.rows a ⬝ᵥ uf b = 0
  unim : IsUnimodularFrame (Fin.addCases sf.cols uf : Fin (r + s) → Fin N → R)

private theorem SplitUnimBisimplex.ext {R : Type u} [CommRing R] {N r s : ℕ}
    {x y : SplitUnimBisimplex R N r s} (hsf : x.sf = y.sf) (huf : x.uf = y.uf) : x = y := by
  cases x
  cases y
  subst hsf
  subst huf
  rfl

private theorem SplitUnimBisimplex.uf_unim {R : Type u} [CommRing R] {N r s : ℕ}
    (x : SplitUnimBisimplex R N r s) : IsUnimodularFrame x.uf := by
  obtain ⟨w, hw⟩ := x.unim
  refine ⟨fun b ↦ w (Fin.natAdd r b), fun a b ↦ ?_⟩
  simpa only [Fin.addCases_right, Fin.natAdd_inj] using hw (Fin.natAdd r a) (Fin.natAdd r b)

private def biCast {R : Type u} [CommRing R] {N r₁ r₂ s₁ s₂ : ℕ} (hr : r₁ = r₂) (hs : s₁ = s₂)
    (x : SplitUnimBisimplex R N r₁ s₁ →₀ ℤ) : SplitUnimBisimplex R N r₂ s₂ →₀ ℤ :=
  hr ▸ hs ▸ x

private theorem biCast_rfl {R : Type u} [CommRing R] {N r s : ℕ}
    (x : SplitUnimBisimplex R N r s →₀ ℤ) : biCast rfl rfl x = x := rfl

private theorem biCast_biCast {R : Type u} [CommRing R] {N r₁ r₂ r₃ s₁ s₂ s₃ : ℕ} :
    ∀ (hr₁ : r₁ = r₂) (hr₂ : r₂ = r₃) (hs₁ : s₁ = s₂) (hs₂ : s₂ = s₃)
      (x : SplitUnimBisimplex R N r₁ s₁ →₀ ℤ),
    biCast hr₂ hs₂ (biCast hr₁ hs₁ x) = biCast (hr₁.trans hr₂) (hs₁.trans hs₂) x
  | rfl, rfl, rfl, rfl, _ => rfl

private theorem biCast_zero {R : Type u} [CommRing R] {N r₁ r₂ s₁ s₂ : ℕ} :
    ∀ (hr : r₁ = r₂) (hs : s₁ = s₂), biCast (R := R) (N := N) hr hs 0 = 0
  | rfl, rfl => rfl

private theorem biCast_sub {R : Type u} [CommRing R] {N r₁ r₂ s₁ s₂ : ℕ} :
    ∀ (hr : r₁ = r₂) (hs : s₁ = s₂) (x y : SplitUnimBisimplex R N r₁ s₁ →₀ ℤ),
    biCast hr hs (x - y) = biCast hr hs x - biCast hr hs y
  | rfl, rfl, _, _ => rfl

private theorem fin_last_sub {p k : ℕ} (hk : k + 1 ≤ p + 1) :
    p + 1 - (Fin.last k).1 = p + 1 - (k + 1) + 1 := by
  simp only [Fin.val_last]
  omega

private theorem fin_castSucc_sub {p s : ℕ} (hs : s ≤ p + 1) (j : Fin s) :
    p + 1 - j.castSucc.1 = p + 1 - (j.1 + 1) + 1 := by
  simp only [Fin.val_castSucc]
  omega

private theorem fin_succ_sub_val {p r : ℕ} (hr : r + 1 ≤ p + 1) (hlt : p + 1 - (r + 1) < p + 2) :
    (⟨p + 1 - (r + 1), hlt⟩ : Fin (p + 2)).1 + 1 = p + 2 - (r + 1) := by
  dsimp only
  omega

private theorem fin_castAdd_ne_natAdd {a b : ℕ} (i : Fin a) (j : Fin b) :
    Fin.castAdd b i ≠ Fin.natAdd a j := fun h ↦ by
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  omega

private theorem biCast_dep {R : Type u} [CommRing R] {N n r s : ℕ} {f g : Fin n → ℕ}
    (F : (j : Fin n) → SplitUnimBisimplex R N (f j) (g j) →₀ ℤ) {i j : Fin n} :
    ∀ (_ : i = j) (hr₁ : f i = r) (hs₁ : g i = s) (hr₂ : f j = r) (hs₂ : g j = s),
    biCast hr₁ hs₁ (F i) = biCast hr₂ hs₂ (F j)
  | rfl, _, _, _, _ => rfl

private def biFaceH {R : Type u} [CommRing R] {N r s : ℕ} (i : Fin (r + 1))
    (x : SplitUnimBisimplex R N (r + 1) s) : SplitUnimBisimplex R N r s where
  sf := splitFrameFace i x.sf
  uf := x.uf
  orth a b := x.orth (i.succAbove a) b
  unim := by
    obtain ⟨w, hw⟩ := x.unim
    let i' : Fin ((r + s) + 1) := ⟨i.1, by omega⟩
    let step : Fin (r + s) → Fin ((r + 1) + s) := fun j ↦
      Fin.cast (Nat.succ_add r s).symm (i'.succAbove j)
    have hstep_inj : Function.Injective step := fun a b hab ↦
      (Fin.strictMono_succAbove i').injective ((Fin.cast_injective _).eq_iff.mp hab)
    refine ⟨w ∘ step, fun a b ↦ ?_⟩
    have hval : ∀ j : Fin (r + s),
        (Fin.addCases x.sf.cols x.uf : Fin ((r + 1) + s) → Fin N → R) (step j) =
          (Fin.addCases (splitFrameFace i x.sf).cols x.uf : Fin (r + s) → Fin N → R) j := by
      intro j
      by_cases hj : j.1 < r
      · let jr : Fin r := ⟨j.1, hj⟩
        have hj_eq : j = Fin.castAdd s jr := Fin.ext rfl
        have hs_eq : step j = Fin.castAdd s (i.succAbove jr) := by
          apply Fin.ext
          simp only [step, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_castAdd, i', jr]
          by_cases hji : j.1 < i.1
          · simp [hji]
          · simp [hji]
        rw [hs_eq, hj_eq]
        simp only [Fin.addCases_left]
        rfl
      · let js : Fin s := ⟨j.1 - r, by omega⟩
        have hj_eq : j = Fin.natAdd r js := Fin.ext (by
          dsimp only [Fin.natAdd, js]
          omega)
        have hs_eq : step j = Fin.natAdd (r + 1) js := by
          apply Fin.ext
          simp only [step, Fin.val_cast, Fin.succAbove, Fin.lt_def, Fin.val_natAdd,
            Fin.val_castSucc, i', js]
          have hnot : ¬ j.1 < i.1 := by omega
          simp only [hnot, ↓reduceIte, Fin.val_succ]
          omega
        rw [hs_eq, hj_eq]
        simp only [Fin.addCases_right]
    rw [Function.comp_apply, ← hval b]
    simpa only [hstep_inj.eq_iff] using hw (step a) (step b)

private def biFaceV {R : Type u} [CommRing R] {N r s : ℕ} (j : Fin (s + 1))
    (x : SplitUnimBisimplex R N r (s + 1)) : SplitUnimBisimplex R N r s where
  sf := x.sf
  uf := x.uf ∘ j.succAbove
  orth a b := x.orth a (j.succAbove b)
  unim := by
    obtain ⟨w, hw⟩ := x.unim
    let step : Fin (r + s) → Fin (r + (s + 1)) := fun m ↦
      Fin.addCases (fun a ↦ Fin.castAdd (s + 1) a) (fun b ↦ Fin.natAdd r (j.succAbove b)) m
    have hstep_inj : Function.Injective step := fun a b hab ↦ by
      refine Fin.addCases (fun a1 ↦ Fin.addCases (fun b1 ↦ ?_) (fun b2 ↦ ?_) b)
        (fun a2 ↦ Fin.addCases (fun b1 ↦ ?_) (fun b2 ↦ ?_) b) a hab
      · simp only [step, Fin.addCases_left, Fin.castAdd_inj]
        intro h
        rw [h]
      · simp only [step, Fin.addCases_left, Fin.addCases_right]
        exact fun h ↦ absurd h (fin_castAdd_ne_natAdd _ _)
      · simp only [step, Fin.addCases_left, Fin.addCases_right]
        exact fun h ↦ absurd h.symm (fin_castAdd_ne_natAdd _ _)
      · simp only [step, Fin.addCases_right, Fin.natAdd_inj]
        intro h
        rw [(Fin.strictMono_succAbove j).injective h]
    refine ⟨w ∘ step, fun a b ↦ ?_⟩
    have hval : ∀ m : Fin (r + s),
        (Fin.addCases x.sf.cols x.uf : Fin (r + (s + 1)) → Fin N → R) (step m) =
          (Fin.addCases x.sf.cols (x.uf ∘ j.succAbove) : Fin (r + s) → Fin N → R) m :=
      fun m ↦ Fin.addCases (fun _ ↦ by simp [step]) (fun _ ↦ by simp [step]) m
    rw [Function.comp_apply, ← hval b]
    simpa only [hstep_inj.eq_iff] using hw (step a) (step b)

private def biHoriz (R : Type u) [CommRing R] (N r s : ℕ) :
    (SplitUnimBisimplex R N (r + 1) s →₀ ℤ) →ₗ[ℤ] (SplitUnimBisimplex R N r s →₀ ℤ) :=
  Finsupp.lsum ℤ fun x ↦ ∑ i : Fin (r + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.lsingle (biFaceH i x)

private def biVert (R : Type u) [CommRing R] (N r s : ℕ) :
    (SplitUnimBisimplex R N r (s + 1) →₀ ℤ) →ₗ[ℤ] (SplitUnimBisimplex R N r s →₀ ℤ) :=
  Finsupp.lsum ℤ fun x ↦ ∑ j : Fin (s + 1), (-1 : ℤ) ^ (j : ℕ) • Finsupp.lsingle (biFaceV j x)

private theorem biHoriz_single {R : Type u} [CommRing R] (N r s : ℕ)
    (x : SplitUnimBisimplex R N (r + 1) s) (c : ℤ) :
    biHoriz R N r s (Finsupp.single x c) =
      ∑ i : Fin (r + 1), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (biFaceH i x) c := by
  simp [biHoriz]

private theorem biVert_single {R : Type u} [CommRing R] (N r s : ℕ)
    (x : SplitUnimBisimplex R N r (s + 1)) (c : ℤ) :
    biVert R N r s (Finsupp.single x c) =
      ∑ j : Fin (s + 1), (-1 : ℤ) ^ (j : ℕ) • Finsupp.single (biFaceV j x) c := by
  simp [biVert]

private theorem biCast_biHoriz {R : Type u} [CommRing R] {N r₁ r₂ s₁ s₂ : ℕ} :
    ∀ (hr : r₁ = r₂) (hs : s₁ = s₂) (x : SplitUnimBisimplex R N (r₁ + 1) s₁ →₀ ℤ),
    biCast hr hs (biHoriz R N r₁ s₁ x) = biHoriz R N r₂ s₂ (biCast (congrArg Nat.succ hr) hs x)
  | rfl, rfl, _ => rfl

private theorem biCast_biVert {R : Type u} [CommRing R] {N r₁ r₂ s₁ s₂ : ℕ} :
    ∀ (hr : r₁ = r₂) (hs : s₁ = s₂) (x : SplitUnimBisimplex R N r₁ (s₁ + 1) →₀ ℤ),
    biCast hr hs (biVert R N r₁ s₁ x) = biVert R N r₂ s₂ (biCast hr (congrArg Nat.succ hs) x)
  | rfl, rfl, _ => rfl

private theorem biVert_comp_biHoriz (R : Type u) [CommRing R] (N r s : ℕ) :
    (biVert R N r s).comp (biHoriz R N r (s + 1)) =
      (biHoriz R N r s).comp (biVert R N (r + 1) s) := by
  refine Finsupp.lhom_ext fun x c ↦ ?_
  simp only [LinearMap.comp_apply, biHoriz_single, biVert_single, map_sum, LinearMap.map_smul,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  rfl

private def colFiber {R : Type u} [CommRing R] {N r : ℕ} (σ : SplitUnimodularFrame r N R) :
    TupleComplex (Fin N → R) where
  simplices s := { τ | (∀ a b, σ.rows a ⬝ᵥ τ b = 0) ∧
    IsUnimodularFrame (Fin.addCases σ.cols τ : Fin (r + s) → Fin N → R) }
  mem_zero := ⟨fun _ b ↦ Fin.elim0 b, ⟨σ.rows, fun a b ↦ by
    have hb : b = Fin.castAdd 0 b := Fin.ext rfl
    conv_lhs => rw [hb]
    simp only [Fin.addCases_left]
    exact σ.biorthogonal a b⟩⟩
  mem_face j h := ⟨fun a b ↦ h.1 a (j.succAbove b), (biFaceV j ⟨σ, _, h.1, h.2⟩).unim⟩

private def rowFiber {R : Type u} [CommRing R] {N s : ℕ} (τ : Fin s → Fin N → R)
    (hτ : IsUnimodularFrame τ) : TupleComplex ((Fin N → R) × (Fin N → R)) where
  simplices r := { σ | (splitTupleComplex R N).mem r σ ∧
    (∀ a b, (σ a).2 ⬝ᵥ τ b = 0) ∧
    IsUnimodularFrame (Fin.addCases (fun a ↦ (σ a).1) τ : Fin (r + s) → Fin N → R) }
  mem_zero := ⟨fun a ↦ Fin.elim0 a, fun a ↦ Fin.elim0 a, by
    obtain ⟨w, hw⟩ := hτ
    refine ⟨fun a ↦ w (Fin.cast (Nat.zero_add s) a), fun a b ↦ ?_⟩
    have hb : b = Fin.natAdd 0 (Fin.cast (Nat.zero_add s) b) := Fin.ext (by simp)
    have hval : (Fin.addCases (fun a : Fin 0 ↦ (Fin.elim0 a : (Fin N → R) × (Fin N → R)).1) τ :
        Fin (0 + s) → Fin N → R) b = τ (Fin.cast (Nat.zero_add s) b) := by
      conv_lhs => rw [hb]
      exact Fin.addCases_right _
    rw [hval]
    have hiff : a = b ↔ Fin.cast (Nat.zero_add s) a = Fin.cast (Nat.zero_add s) b :=
      (Fin.cast_injective (Nat.zero_add s)).eq_iff.symm
    simpa only [hiff] using hw (Fin.cast (Nat.zero_add s) a) (Fin.cast (Nat.zero_add s) b)⟩
  mem_face {_} {σ} i h := ⟨(splitTupleComplex R N).mem_face i h.1,
    fun a b ↦ h.2.1 (i.succAbove a) b,
    (biFaceH i ⟨⟨fun a ↦ (σ a).1, fun a ↦ (σ a).2, h.1⟩, τ, h.2.1, h.2.2⟩).unim⟩

private def rowLift {R : Type u} [CommRing R] {N s : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (k : ℕ)
    (σ : TSimplex (rowFiber u.1 u.2) k) : SplitUnimBisimplex R N k s :=
  ⟨⟨fun a ↦ (σ.1 a).1, fun a ↦ (σ.1 a).2, σ.2.1⟩, u.1, σ.2.2.1, σ.2.2.2⟩

private def rowSimplex {R : Type u} [CommRing R] {N s k : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (x : SplitUnimBisimplex R N k s)
    (h : x.uf = u.1) : TSimplex (rowFiber u.1 u.2) k :=
  ⟨fun a ↦ (x.sf.cols a, x.sf.rows a), x.sf.biorthogonal, h ▸ x.orth, h ▸ x.unim⟩

private def rowProj {R : Type u} [CommRing R] {N s : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (k : ℕ) :
    (SplitUnimBisimplex R N k s →₀ ℤ) →ₗ[ℤ] (TSimplex (rowFiber u.1 u.2) k →₀ ℤ) := by
  classical
  exact Finsupp.lsum ℤ fun x ↦
    if h : x.uf = u.1 then Finsupp.lsingle (R := ℤ) (rowSimplex u x h) else 0

private theorem rowLift_comm {R : Type u} [CommRing R] {N s : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (k : ℕ) :
    (biHoriz R N k s).comp (Finsupp.lmapDomain ℤ ℤ (rowLift u (k + 1))) =
      (Finsupp.lmapDomain ℤ ℤ (rowLift u k)).comp (tBoundary (rowFiber u.1 u.2) k) := by
  refine Finsupp.lhom_ext fun σ c ↦ ?_
  simp only [LinearMap.comp_apply, biHoriz_single, tBoundary_single, map_sum,
    LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rfl

private theorem rowProj_single_eq {R : Type u} [CommRing R] {N s k : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (x : SplitUnimBisimplex R N k s)
    (h : x.uf = u.1) (c : ℤ) :
    rowProj u k (Finsupp.single x c) = Finsupp.single (rowSimplex u x h) c := by
  classical
  dsimp only [rowProj]
  rw [Finsupp.lsum_single]
  simp only [h, ↓reduceDIte]
  rfl

private theorem rowProj_single_ne {R : Type u} [CommRing R] {N s k : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (x : SplitUnimBisimplex R N k s)
    (h : x.uf ≠ u.1) (c : ℤ) :
    rowProj u k (Finsupp.single x c) = 0 := by
  classical
  dsimp only [rowProj]
  rw [Finsupp.lsum_single]
  simp only [h, ↓reduceDIte, LinearMap.zero_apply]

private theorem rowProj_comm {R : Type u} [CommRing R] {N s : ℕ}
    (u : { v : Fin s → Fin N → R // IsUnimodularFrame v }) (k : ℕ) :
    (tBoundary (rowFiber u.1 u.2) k).comp (rowProj u (k + 1)) =
      (rowProj u k).comp (biHoriz R N k s) := by
  refine Finsupp.lhom_ext fun x c ↦ ?_
  simp only [LinearMap.comp_apply, biHoriz_single, map_sum, LinearMap.map_smul]
  by_cases h : x.uf = u.1
  · rw [rowProj_single_eq u x h c, tBoundary_single]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowProj_single_eq u (biFaceH i x) h c]
    rfl
  · rw [rowProj_single_ne u x h c, map_zero]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [rowProj_single_ne u (biFaceH i x) h c, smul_zero]

private theorem rowDecomp {R : Type u} [CommRing R] {N s k : ℕ}
    [DecidableEq { v : Fin s → Fin N → R // IsUnimodularFrame v }]
    (z : SplitUnimBisimplex R N k s →₀ ℤ) :
    z = ∑ u ∈ z.support.image
      (fun x ↦ (⟨x.uf, x.uf_unim⟩ : { v : Fin s → Fin N → R // IsUnimodularFrame v })),
      Finsupp.lmapDomain ℤ ℤ (rowLift u k) (rowProj u k z) := by
  classical
  conv_lhs => rw [← Finsupp.sum_single z]
  rw [Finsupp.sum]
  have hinner : ∀ u : { v : Fin s → Fin N → R // IsUnimodularFrame v },
      Finsupp.lmapDomain ℤ ℤ (rowLift u k) (rowProj u k z) =
        ∑ x ∈ z.support, if x.uf = u.1 then Finsupp.single x (z x) else 0 := fun u ↦ by
    conv_lhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases h : x.uf = u.1
    · rw [rowProj_single_eq u x h (z x), Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      simp only [h, ↓reduceIte]
      congr 1
      exact SplitUnimBisimplex.ext rfl h.symm
    · rw [rowProj_single_ne u x h (z x), map_zero]
      simp only [h, ↓reduceIte]
  simp only [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [Finset.sum_eq_single
    (⟨x.uf, x.uf_unim⟩ : { v : Fin s → Fin N → R // IsUnimodularFrame v })
    (fun u _ hne ↦ by
      have hne' : x.uf ≠ u.1 := fun h ↦ hne (Subtype.ext h.symm)
      simp [hne'])
    (fun h ↦ absurd (Finset.mem_image.mpr ⟨x, hx, rfl⟩) h)]
  simp

private theorem biHoriz_comp_biHoriz (R : Type u) [CommRing R] (N r s : ℕ) :
    (biHoriz R N r s).comp (biHoriz R N (r + 1) s) = 0 := by
  refine Finsupp.lhom_ext fun x c ↦ ?_
  let u : { v : Fin s → Fin N → R // IsUnimodularFrame v } := ⟨x.uf, x.uf_unim⟩
  let σx : TSimplex (rowFiber u.1 u.2) (r + 2) :=
    ⟨fun a ↦ (x.sf.cols a, x.sf.rows a), x.sf.biorthogonal, x.orth, x.unim⟩
  have hx_eq : Finsupp.lmapDomain ℤ ℤ (rowLift u (r + 2)) (Finsupp.single σx c) =
      Finsupp.single x c := by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hx_eq,
    ← LinearMap.comp_apply (biHoriz R N (r + 1) s), rowLift_comm u (r + 1),
    LinearMap.comp_apply, ← LinearMap.comp_apply (biHoriz R N r s), rowLift_comm u r,
    LinearMap.comp_apply, ← LinearMap.comp_apply (tBoundary (rowFiber u.1 u.2) r),
    tBoundary_comp_tBoundary, LinearMap.zero_apply, map_zero]

private theorem biVert_comp_biVert (R : Type u) [CommRing R] (N r s : ℕ) :
    (biVert R N r s).comp (biVert R N r (s + 1)) = 0 := by
  refine Finsupp.lhom_ext fun x c ↦ ?_
  let lift : ∀ k, TSimplex (colFiber x.sf) k → SplitUnimBisimplex R N r k := fun _ τ ↦
    ⟨x.sf, τ.1, τ.2.1, τ.2.2⟩
  have hcomm : ∀ k, (biVert R N r k).comp (Finsupp.lmapDomain ℤ ℤ (lift (k + 1))) =
      (Finsupp.lmapDomain ℤ ℤ (lift k)).comp (tBoundary (colFiber x.sf) k) := fun k ↦ by
    refine Finsupp.lhom_ext fun τ d ↦ ?_
    simp only [LinearMap.comp_apply, biVert_single, tBoundary_single, map_sum,
      LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  let τx : TSimplex (colFiber x.sf) (s + 2) := ⟨x.uf, x.orth, x.unim⟩
  have hx_eq : Finsupp.lmapDomain ℤ ℤ (lift (s + 2)) (Finsupp.single τx c) =
      Finsupp.single x c := by
    rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [LinearMap.comp_apply, LinearMap.zero_apply, ← hx_eq,
    ← LinearMap.comp_apply (biVert R N r (s + 1)), hcomm (s + 1),
    LinearMap.comp_apply, ← LinearMap.comp_apply (biVert R N r s), hcomm s,
    LinearMap.comp_apply, ← LinearMap.comp_apply (tBoundary (colFiber x.sf) s),
    tBoundary_comp_tBoundary, LinearMap.zero_apply, map_zero]

private theorem colFiber_tExact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {N r s : ℕ} (hr : r = 0 ∨ r + 2 ≤ N) (hs : 2 * s + 1 ≤ N - r)
    (σ : SplitUnimodularFrame r N R) : TExact (colFiber σ) s := by
  obtain ⟨g, hg⟩ := exists_gl_splitFrameAct_eq_tailStdSplitFrame hr σ
  let M : ℕ := N - r
  have hMN : M + r = N := by omega
  let embed : (Fin M → R) → (Fin N → R) := fun v ↦
    g⁻¹.val *ᵥ ((Fin.addCases v (0 : Fin r → R) : Fin (M + r) → R) ∘ Fin.cast hMN.symm)
  have htail_idx : ∀ a : Fin r,
      Fin.cast hMN.symm (⟨N - 1 - a.1, by omega⟩ : Fin N) =
        Fin.natAdd M ⟨r - 1 - a.1, by omega⟩ := fun a ↦
    Fin.ext (by
      simp only [Fin.val_cast, Fin.val_natAdd]
      omega)
  have hzero_tail : ∀ {k} (τ : TSimplex (colFiber σ) k) (b : Fin k) (a : Fin r),
      (g.val *ᵥ τ.1 b) (Fin.cast hMN (Fin.natAdd M a)) = 0 := by
    intro k τ b a
    let a' : Fin r := ⟨r - 1 - a.1, by omega⟩
    have hidx : Fin.cast hMN (Fin.natAdd M a) = ⟨N - 1 - a'.1, by omega⟩ :=
      Fin.ext (by
        simp only [Fin.val_cast, Fin.val_natAdd, a']
        omega)
    rw [hidx]
    have h0 := τ.2.1 a' b
    rw [← dotProduct_gl_act g] at h0
    have hrow_a := congrArg (fun f : SplitUnimodularFrame r N R ↦ f.rows a') hg
    change (g⁻¹).val.transpose *ᵥ σ.rows a' = Pi.single ⟨N - 1 - a'.1, by omega⟩ 1 at hrow_a
    rw [hrow_a] at h0
    simpa [dotProduct, Pi.single_apply] using h0
  refine tExact_of_simplexRetract
    (T₁ := unimodularTupleComplex R M)
    (T₂ := colFiber σ)
    (fun k τ ↦ ⟨embed ∘ τ.1, fun a b ↦ by
      rw [← dotProduct_gl_act g]
      have hrow_a := congrArg (fun f : SplitUnimodularFrame r N R ↦ f.rows a) hg
      change (g⁻¹).val.transpose *ᵥ σ.rows a = Pi.single ⟨N - 1 - a.1, by omega⟩ 1 at hrow_a
      rw [hrow_a, Function.comp_apply, dotProduct]
      rw [Finset.sum_eq_single (⟨N - 1 - a.1, by omega⟩ : Fin N)
        (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
        (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul]
      dsimp only [embed]
      rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec, Function.comp_apply,
        htail_idx a, Fin.addCases_right]
      rfl, by
      obtain ⟨w, hw⟩ := τ.2
      have hact : IsUnimodularFrame (fun z : Fin (r + k) ↦
          g.val *ᵥ (Fin.addCases σ.cols (embed ∘ τ.1) : Fin (r + k) → Fin N → R) z) := by
        refine ⟨Fin.addCases (fun a : Fin r ↦ Pi.single ⟨N - 1 - a.1, by omega⟩ 1)
          (fun b : Fin k ↦ (Fin.addCases (w b) (0 : Fin r → R) : Fin (M + r) → R) ∘
            Fin.cast hMN.symm), fun x y ↦ ?_⟩
        have hcol_y : ∀ z : Fin (r + k),
            g.val *ᵥ (Fin.addCases σ.cols (embed ∘ τ.1) : Fin (r + k) → Fin N → R) z =
              (Fin.addCases (fun a : Fin r ↦ Pi.single (⟨N - 1 - a.1, by omega⟩ : Fin N) 1)
                (fun b : Fin k ↦ (Fin.addCases (τ.1 b) (0 : Fin r → R) : Fin (M + r) → R) ∘
                  Fin.cast hMN.symm) : Fin (r + k) → Fin N → R) z := fun z ↦ by
          refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) z
          · simp only [Fin.addCases_left]
            exact congrArg (fun f : SplitUnimodularFrame r N R ↦ f.cols a) hg
          · simp only [Fin.addCases_right, Function.comp_apply, embed, Matrix.mulVec_mulVec,
              Units.mul_inv, Matrix.one_mulVec]
        simp only [hcol_y y]
        refine Fin.addCases (fun a ↦ Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) y)
          (fun b ↦ Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) y) x
        · simp only [Fin.addCases_left, Fin.castAdd_inj]
          exact (tailStdSplitFrame r N R (by omega)).biorthogonal a a'
        · simp only [Fin.addCases_left, Fin.addCases_right, fin_castAdd_ne_natAdd a b', ↓reduceIte]
          rw [Finset.sum_eq_single (⟨N - 1 - a.1, by omega⟩ : Fin N)
            (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
            (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, one_mul,
            Function.comp_apply, htail_idx a, Fin.addCases_right]
          rfl
        · simp only [Fin.addCases_left, Fin.addCases_right, (fin_castAdd_ne_natAdd a' b).symm,
            ↓reduceIte]
          rw [Finset.sum_eq_single (⟨N - 1 - a'.1, by omega⟩ : Fin N)
            (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
            (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one,
            Function.comp_apply, htail_idx a', Fin.addCases_right]
          rfl
        · simp only [Fin.addCases_right, Fin.natAdd_inj]
          change ((Fin.addCases (w b) (0 : Fin r → R) : Fin (M + r) → R) ∘ Fin.cast hMN.symm) ⬝ᵥ
              ((Fin.addCases (τ.1 b') (0 : Fin r → R) : Fin (M + r) → R) ∘ Fin.cast hMN.symm) = _
          rw [dotProduct_addCases_cast hMN, dotProduct_zero, add_zero]
          exact hw b b'
      have hinv := isUnimodularFrame_actGL g⁻¹ hact
      convert hinv using 1
      funext z
      simp [Matrix.mulVec_mulVec]⟩)
    (fun k τ ↦ ⟨fun b m ↦ (g.val *ᵥ τ.1 b) (Fin.cast hMN (Fin.castAdd r m)), by
      obtain ⟨w, hw⟩ := isUnimodularFrame_actGL g τ.2.2
      refine ⟨fun b m ↦ w (Fin.natAdd r b) (Fin.cast hMN (Fin.castAdd r m)), fun b₁ b₂ ↦ ?_⟩
      have h12 := hw (Fin.natAdd r b₁) (Fin.natAdd r b₂)
      simp only [Fin.addCases_right, Fin.natAdd_inj] at h12
      change w (Fin.natAdd r b₁) ⬝ᵥ (g.val *ᵥ τ.1 b₂) = _ at h12
      rw [dotProduct_cast_add hMN] at h12
      have h0 : (fun a : Fin r ↦ (g.val *ᵥ τ.1 b₂) (Fin.cast hMN (Fin.natAdd M a))) = 0 :=
        funext fun a ↦ hzero_tail τ b₂ a
      rw [h0, dotProduct_zero, add_zero] at h12
      exact h12⟩)
    (fun k τ ↦ Subtype.ext (funext fun b ↦ by
      have h0 : (fun a : Fin r ↦ (g.val *ᵥ τ.1 b) (Fin.cast hMN (Fin.natAdd M a))) = 0 :=
        funext fun a ↦ hzero_tail τ b a
      dsimp only [embed, Function.comp_apply]
      rw [← h0, addCases_proj_eq hMN, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]))
    (fun _ _ ↦ Subtype.ext rfl)
    (fun _ _ ↦ Subtype.ext rfl)
    (unimodularFrame_acyclic R hs)

private def rowFiberBlowupData {R : Type u} [CommRing R] {N s : ℕ} (hsN : s ≤ N)
    (τ : Fin s → Fin N → R) (hτ : IsUnimodularFrame τ) (g : GL (Fin N) R)
    (hg : frameAct g ⟨τ, hτ⟩ = stdFrame s N R hsN) :
    ∀ r, TSimplex (splitBlowupComplex R (N - s) (Fin s → R)) r ≃ TSimplex (rowFiber τ hτ) r := by
  let M : ℕ := N - s
  have hsM : s + M = N := by omega
  let embed : (((Fin M → R) × (Fin M → R)) × (Fin s → R)) → ((Fin N → R) × (Fin N → R)) :=
    fun x ↦
      (g⁻¹.val *ᵥ ((Fin.addCases x.2 x.1.1 : Fin (s + M) → R) ∘ Fin.cast hsM.symm),
        g.val.transpose *ᵥ ((Fin.addCases (0 : Fin s → R) x.1.2 : Fin (s + M) → R) ∘
          Fin.cast hsM.symm))
  have hg_τ : ∀ b : Fin s, g.val *ᵥ τ b = Pi.single (Fin.castLE hsN b) 1 := fun b ↦
    congrArg (fun u : UnimodularFrame s N R ↦ u.1 b) hg
  have hcast_le : ∀ b : Fin s, Fin.cast hsM.symm (Fin.castLE hsN b) = Fin.castAdd M b :=
    fun _ ↦ Fin.ext rfl
  intro r
  refine
    { toFun := fun σ ↦ ⟨embed ∘ σ.1, fun a b ↦ by
        rw [← dotProduct_gl_act g]
        dsimp only [embed, Function.comp_apply]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
          Matrix.one_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec,
          dotProduct_addCases_cast hsM, zero_dotProduct, zero_add]
        exact σ.2 a b, fun a b ↦ by
        rw [← dotProduct_gl_act g, hg_τ b]
        dsimp only [embed, Function.comp_apply]
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
          Matrix.one_mulVec, dotProduct]
        rw [Finset.sum_eq_single (Fin.castLE hsN b)
          (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
          (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one,
          Function.comp_apply, hcast_le b, Fin.addCases_left]
        rfl, by
        have hact : IsUnimodularFrame (fun z : Fin (r + s) ↦ g.val *ᵥ
            (Fin.addCases (fun a ↦ (embed (σ.1 a)).1) τ : Fin (r + s) → Fin N → R) z) := by
          let ws : Fin s → Fin N → R := fun b ↦
            (Fin.addCases (Pi.single b (1 : R))
              (fun m ↦ -∑ c : Fin r, (σ.1 c).2 b * (σ.1 c).1.2 m) : Fin (s + M) → R) ∘
              Fin.cast hsM.symm
          refine ⟨Fin.addCases (fun a : Fin r ↦
              (Fin.addCases (0 : Fin s → R) (σ.1 a).1.2 : Fin (s + M) → R) ∘ Fin.cast hsM.symm)
            ws, fun x y ↦ ?_⟩
          have hcol_y : ∀ z : Fin (r + s),
              g.val *ᵥ (Fin.addCases (fun a ↦ (embed (σ.1 a)).1) τ : Fin (r + s) → Fin N → R) z =
                (Fin.addCases (fun a : Fin r ↦
                  (Fin.addCases (σ.1 a).2 (σ.1 a).1.1 : Fin (s + M) → R) ∘ Fin.cast hsM.symm)
                  (fun b : Fin s ↦ Pi.single (Fin.castLE hsN b) 1) :
                    Fin (r + s) → Fin N → R) z := fun z ↦ by
            refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) z
            · simp only [Fin.addCases_left, embed, Matrix.mulVec_mulVec, Units.mul_inv,
                Matrix.one_mulVec]
            · simp only [Fin.addCases_right, hg_τ b]
          simp only [hcol_y y]
          refine Fin.addCases (fun a ↦ Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) y)
            (fun b ↦ Fin.addCases (fun a' ↦ ?_) (fun b' ↦ ?_) y) x
          · simp only [Fin.addCases_left, Fin.castAdd_inj]
            change ((Fin.addCases (0 : Fin s → R) (σ.1 a).1.2 : Fin (s + M) → R) ∘
                Fin.cast hsM.symm) ⬝ᵥ
                ((Fin.addCases (σ.1 a').2 (σ.1 a').1.1 : Fin (s + M) → R) ∘
                  Fin.cast hsM.symm) = _
            rw [dotProduct_addCases_cast hsM, zero_dotProduct, zero_add]
            exact σ.2 a a'
          · simp only [Fin.addCases_left, Fin.addCases_right, fin_castAdd_ne_natAdd a b',
              ↓reduceIte]
            rw [Finset.sum_eq_single (Fin.castLE hsN b')
              (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
              (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one,
              Function.comp_apply, hcast_le b', Fin.addCases_left]
            rfl
          · simp only [Fin.addCases_left, Fin.addCases_right, (fin_castAdd_ne_natAdd a' b).symm,
              ↓reduceIte]
            change ws b ⬝ᵥ ((Fin.addCases (σ.1 a').2 (σ.1 a').1.1 : Fin (s + M) → R) ∘
              Fin.cast hsM.symm) = 0
            dsimp only [ws]
            rw [dotProduct_addCases_cast hsM, single_dotProduct, one_mul, dotProduct]
            simp only [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
            rw [Finset.sum_comm]
            have hinner : (∑ c : Fin r, ∑ m' : Fin M,
                (σ.1 c).2 b * (σ.1 c).1.2 m' * (σ.1 a').1.1 m') = (σ.1 a').2 b := by
              have hterm : ∀ c : Fin r, (∑ m' : Fin M,
                  (σ.1 c).2 b * (σ.1 c).1.2 m' * (σ.1 a').1.1 m') =
                  if c = a' then (σ.1 a').2 b else 0 := fun c ↦ by
                have hmul : (∑ m' : Fin M, (σ.1 c).2 b * (σ.1 c).1.2 m' * (σ.1 a').1.1 m') =
                    (σ.1 c).2 b * ((σ.1 c).1.2 ⬝ᵥ (σ.1 a').1.1) := by
                  rw [dotProduct, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
                have hca_dot : (σ.1 c).1.2 ⬝ᵥ (σ.1 a').1.1 = if c = a' then 1 else 0 := σ.2 c a'
                rw [hmul, hca_dot]
                by_cases hca : c = a'
                · subst hca
                  simp
                · simp [hca]
              simp [hterm]
            rw [hinner, add_neg_cancel]
          · simp only [Fin.addCases_right, Fin.natAdd_inj]
            rw [Finset.sum_eq_single (Fin.castLE hsN b')
              (fun m _ hm ↦ by simp [Pi.single_eq_of_ne hm])
              (fun h ↦ absurd (Finset.mem_univ _) h), Pi.single_eq_same, mul_one]
            simp only [ws, Function.comp_apply, hcast_le b', Fin.addCases_left, Pi.single_apply,
              eq_comm]
        have hinv := isUnimodularFrame_actGL g⁻¹ hact
        convert hinv using 1
        funext z
        simp [Matrix.mulVec_mulVec]⟩
      invFun := fun σ ↦ ⟨fun a ↦
        ((fun m ↦ (g.val *ᵥ (σ.1 a).1) (Fin.cast hsM (Fin.natAdd s m)),
          fun m ↦ ((g⁻¹).val.transpose *ᵥ (σ.1 a).2) (Fin.cast hsM (Fin.natAdd s m))),
          fun b ↦ (g.val *ᵥ (σ.1 a).1) (Fin.cast hsM (Fin.castAdd M b))), fun a₁ a₂ ↦ by
        have hzero_r : (fun b : Fin s ↦ ((g⁻¹).val.transpose *ᵥ (σ.1 a₁).2)
            (Fin.cast hsM (Fin.castAdd M b))) = 0 := funext fun b ↦ by
          have h0 := σ.2.2.1 a₁ b
          rw [← dotProduct_gl_act g, hg_τ b] at h0
          have hc : Fin.cast hsM (Fin.castAdd M b) = Fin.castLE hsN b := Fin.ext rfl
          rw [hc]
          simpa [dotProduct, Pi.single_apply] using h0
        have h12 := σ.2.1 a₁ a₂
        rw [← dotProduct_gl_act g, dotProduct_cast_add hsM, hzero_r, zero_dotProduct,
          zero_add] at h12
        exact h12⟩
      left_inv := fun σ ↦ Subtype.ext (funext fun a ↦ Prod.ext (Prod.ext
        (funext fun m ↦ by
          dsimp only [embed, Function.comp_apply]
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
          simp)
        (funext fun m ↦ by
          dsimp only [embed, Function.comp_apply]
          rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
            Matrix.one_mulVec]
          simp))
        (funext fun b ↦ by
          dsimp only [embed, Function.comp_apply]
          rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
          simp))
      right_inv := fun σ ↦ Subtype.ext (funext fun a ↦ Prod.ext
        (by
          dsimp only [embed, Function.comp_apply]
          rw [addCases_proj_eq hsM, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec])
        (by
          have hzero_r : (fun b : Fin s ↦ ((g⁻¹).val.transpose *ᵥ (σ.1 a).2)
              (Fin.cast hsM (Fin.castAdd M b))) = 0 := funext fun b ↦ by
            have h0 := σ.2.2.1 a b
            rw [← dotProduct_gl_act g, hg_τ b] at h0
            have hc : Fin.cast hsM (Fin.castAdd M b) = Fin.castLE hsN b := Fin.ext rfl
            rw [hc]
            simpa [dotProduct, Pi.single_apply] using h0
          dsimp only [embed, Function.comp_apply]
          rw [← hzero_r, addCases_proj_eq hsM, Matrix.mulVec_mulVec, ← Matrix.transpose_mul,
            Units.inv_mul, Matrix.transpose_one, Matrix.one_mulVec])) }

private theorem biVert_exact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {N r s : ℕ} (hr : r = 0 ∨ r + 2 ≤ N) (hs : 2 * s + 1 ≤ N - r) :
    (s = 0 → Function.Surjective (biVert R N r 0)) ∧
      (∀ q, s = q + 1 → ∀ z : SplitUnimBisimplex R N r (q + 1) →₀ ℤ,
        biVert R N r q z = 0 → z ∈ LinearMap.range (biVert R N r (q + 1))) := by
  classical
  let lift : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ),
      TSimplex (colFiber σ) k → SplitUnimBisimplex R N r k :=
    fun σ _ τ ↦ ⟨σ, τ.1, τ.2.1, τ.2.2⟩
  have hlift_comm : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ),
      (biVert R N r k).comp (Finsupp.lmapDomain ℤ ℤ (lift σ (k + 1))) =
        (Finsupp.lmapDomain ℤ ℤ (lift σ k)).comp (tBoundary (colFiber σ) k) := fun σ k ↦ by
    refine Finsupp.lhom_ext fun τ c ↦ ?_
    simp only [LinearMap.comp_apply, biVert_single, tBoundary_single, map_sum,
      LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  let colSimplex : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ)
      (x : SplitUnimBisimplex R N r k), x.sf = σ → TSimplex (colFiber σ) k :=
    fun _ _ x h ↦ ⟨x.uf, h ▸ x.orth, h ▸ x.unim⟩
  let proj : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ),
      (SplitUnimBisimplex R N r k →₀ ℤ) →ₗ[ℤ] (TSimplex (colFiber σ) k →₀ ℤ) :=
    fun σ k ↦ Finsupp.lsum ℤ fun x ↦
      if h : x.sf = σ then Finsupp.lsingle (R := ℤ) (colSimplex σ k x h) else 0
  have hproj_eq : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ) (x : SplitUnimBisimplex R N r k)
      (h : x.sf = σ) (c : ℤ),
      proj σ k (Finsupp.single x c) = Finsupp.single (colSimplex σ k x h) c := by
    intro σ k x h c
    dsimp only [proj]
    rw [Finsupp.lsum_single]
    simp only [h, ↓reduceDIte]
    rfl
  have hproj_ne : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ) (x : SplitUnimBisimplex R N r k),
      x.sf ≠ σ → ∀ (c : ℤ), proj σ k (Finsupp.single x c) = 0 := by
    intro σ k x h c
    dsimp only [proj]
    rw [Finsupp.lsum_single]
    simp only [h, ↓reduceDIte, LinearMap.zero_apply]
  have hproj_comm : ∀ (σ : SplitUnimodularFrame r N R) (k : ℕ),
      (tBoundary (colFiber σ) k).comp (proj σ (k + 1)) =
        (proj σ k).comp (biVert R N r k) := fun σ k ↦ by
    refine Finsupp.lhom_ext fun x c ↦ ?_
    simp only [LinearMap.comp_apply, biVert_single, map_sum, LinearMap.map_smul]
    by_cases h : x.sf = σ
    · rw [hproj_eq σ (k + 1) x h c, tBoundary_single]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hproj_eq σ k (biFaceV j x) h c]
      rfl
    · rw [hproj_ne σ (k + 1) x h c, map_zero]
      symm
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hproj_ne σ k (biFaceV j x) h c, smul_zero]
  have hdecomp : ∀ (k : ℕ) (z : SplitUnimBisimplex R N r k →₀ ℤ),
      z = ∑ σ ∈ z.support.image (·.sf), Finsupp.lmapDomain ℤ ℤ (lift σ k) (proj σ k z) := by
    intro k z
    conv_lhs => rw [← Finsupp.sum_single z]
    rw [Finsupp.sum]
    have hinner : ∀ σ : SplitUnimodularFrame r N R,
        Finsupp.lmapDomain ℤ ℤ (lift σ k) (proj σ k z) =
          ∑ x ∈ z.support, if x.sf = σ then Finsupp.single x (z x) else 0 := fun σ ↦ by
      conv_lhs => rw [← Finsupp.sum_single z]
      rw [Finsupp.sum, map_sum, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      by_cases h : x.sf = σ
      · rw [hproj_eq σ k x h (z x), Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
        simp only [h, ↓reduceIte]
        congr 1
        exact SplitUnimBisimplex.ext h.symm rfl
      · rw [hproj_ne σ k x h (z x), map_zero]
        simp only [h, ↓reduceIte]
    simp only [hinner]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.sum_eq_single x.sf
      (fun σ _ hne ↦ by simp [Ne.symm hne])
      (fun h ↦ absurd (Finset.mem_image.mpr ⟨x, hx, rfl⟩) h)]
    simp
  refine ⟨fun hs0 ↦ ?_, fun q hsq z hz ↦ ?_⟩
  · subst hs0
    intro z
    choose yFn hyFn using fun σ : SplitUnimodularFrame r N R ↦
      colFiber_tExact hr hs σ (proj σ 0 z)
    refine ⟨∑ σ ∈ z.support.image (·.sf), Finsupp.lmapDomain ℤ ℤ (lift σ 1) (yFn σ), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hdecomp 0 z]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← LinearMap.comp_apply, hlift_comm σ 0, LinearMap.comp_apply, hyFn σ]
  · subst hsq
    choose yFn hyFn using fun σ : SplitUnimodularFrame r N R ↦
      colFiber_tExact hr hs σ (proj σ (q + 1) z) (by
        rw [← LinearMap.comp_apply, hproj_comm σ q, LinearMap.comp_apply, hz, map_zero])
    refine ⟨∑ σ ∈ z.support.image (·.sf), Finsupp.lmapDomain ℤ ℤ (lift σ (q + 2)) (yFn σ), ?_⟩
    rw [map_sum]
    conv_rhs => rw [hdecomp (q + 1) z]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← LinearMap.comp_apply, hlift_comm σ (q + 1), LinearMap.comp_apply, hyFn σ]

private theorem biHoriz_exact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {N r s : ℕ} (hsN : s + 2 ≤ N) (hr : 2 * r + 1 ≤ N - s)
    (hIH : ∀ d M, M ≤ N - s → 2 * d + 1 ≤ M → TExact (splitTupleComplex R M) d) :
    (r = 0 → Function.Surjective (biHoriz R N 0 s)) ∧
      (∀ q, r = q + 1 → ∀ z : SplitUnimBisimplex R N (q + 1) s →₀ ℤ,
        biHoriz R N q s z = 0 → z ∈ LinearMap.range (biHoriz R N (q + 1) s)) := by
  classical
  have hrow_ex : ∀ u : { v : Fin s → Fin N → R // IsUnimodularFrame v },
      TExact (rowFiber u.1 u.2) r := fun u ↦ by
    obtain ⟨g, -, hg⟩ := exists_elementary_act_eq_stdFrame hsN u
    let eqv := rowFiberBlowupData (by omega) u.1 u.2 g hg
    exact tExact_of_simplexRetract
      (T₁ := splitBlowupComplex R (N - s) (Fin s → R))
      (T₂ := rowFiber u.1 u.2)
      (fun k ↦ (eqv k).toFun) (fun k ↦ (eqv k).invFun)
      (fun k σ ↦ (eqv k).right_inv σ) (fun _ _ ↦ Subtype.ext rfl) (fun _ _ ↦ Subtype.ext rfl)
      (splitBlowupComplex_tExact hr hIH)
  refine ⟨fun hr0 ↦ ?_, fun q hrq z hz ↦ ?_⟩
  · subst hr0
    intro z
    choose yFn hyFn using fun u : { v : Fin s → Fin N → R // IsUnimodularFrame v } ↦
      hrow_ex u (rowProj u 0 z)
    refine ⟨∑ u ∈ z.support.image
      (fun x ↦ (⟨x.uf, x.uf_unim⟩ : { v : Fin s → Fin N → R // IsUnimodularFrame v })),
      Finsupp.lmapDomain ℤ ℤ (rowLift u 1) (yFn u), ?_⟩
    rw [map_sum]
    conv_rhs => rw [rowDecomp z]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← LinearMap.comp_apply, rowLift_comm u 0, LinearMap.comp_apply, hyFn u]
  · subst hrq
    choose yFn hyFn using fun u : { v : Fin s → Fin N → R // IsUnimodularFrame v } ↦
      hrow_ex u (rowProj u (q + 1) z) (by
        rw [← LinearMap.comp_apply, rowProj_comm u q, LinearMap.comp_apply, hz, map_zero])
    refine ⟨∑ u ∈ z.support.image
      (fun x ↦ (⟨x.uf, x.uf_unim⟩ : { v : Fin s → Fin N → R // IsUnimodularFrame v })),
      Finsupp.lmapDomain ℤ ℤ (rowLift u (q + 2)) (yFn u), ?_⟩
    rw [map_sum]
    conv_rhs => rw [rowDecomp z]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← LinearMap.comp_apply, rowLift_comm u (q + 1), LinearMap.comp_apply, hyFn u]

private theorem biVert_one_mem_range_biHoriz {R : Type u} [CommRing R] [Ring.HasStableRange 2 R]
    {N p : ℕ} (hp : 1 ≤ p) (hpN : 2 * p + 3 ≤ N)
    (hIH : ∀ d M, M < N → 2 * d + 1 ≤ M → TExact (splitTupleComplex R M) d)
    (y : SplitUnimBisimplex R N (p + 1) 1 →₀ ℤ) (hy : biHoriz R N p 1 y = 0) :
    biVert R N (p + 1) 0 y ∈ LinearMap.range (biHoriz R N (p + 1) 0) := by
  classical
  rw [rowDecomp y, map_sum]
  refine Submodule.sum_mem _ fun u _ ↦ ?_
  obtain ⟨g, -, hg⟩ := exists_elementary_act_eq_stdFrame (by omega : 1 + 2 ≤ N) u
  let eqv := rowFiberBlowupData (by omega) u.1 u.2 g hg
  let B := splitBlowupComplex R (N - 1) (Fin 1 → R)
  let Good : Set (((Fin (N - 1) → R) × (Fin (N - 1) → R)) × (Fin 1 → R)) := { x | x.2 = 0 }
  let zB : TSimplex B (p + 1) →₀ ℤ :=
    Finsupp.lmapDomain ℤ ℤ (eqv (p + 1)).symm (rowProj u (p + 1) y)
  have hcomm_symm : ∀ k, (tBoundary B k).comp (Finsupp.lmapDomain ℤ ℤ (eqv (k + 1)).symm) =
      (Finsupp.lmapDomain ℤ ℤ (eqv k).symm).comp (tBoundary (rowFiber u.1 u.2) k) := fun k ↦ by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.comp_apply, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hcomm_to : ∀ k,
      (tBoundary (rowFiber u.1 u.2) k).comp (Finsupp.lmapDomain ℤ ℤ (eqv (k + 1))) =
        (Finsupp.lmapDomain ℤ ℤ (eqv k)).comp (tBoundary B k) := fun k ↦ by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.comp_apply, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hzB_cyc : tBoundary B p zB = 0 := by
    dsimp only [zB]
    rw [← LinearMap.comp_apply, hcomm_symm, LinearMap.comp_apply,
      ← LinearMap.comp_apply (tBoundary (rowFiber u.1 u.2) p), rowProj_comm u p,
      LinearMap.comp_apply, hy, map_zero, map_zero]
  obtain ⟨wB, hwB⟩ := tExact_mod_good B Good (fun t htp v hv _ ↦
    splitBlowupComplex_leftLink_tExact (by omega) v hv
      (hIH (p - t) (N - 1 - (t + 1)) (by omega) (by omega))) zB hzB_cyc
  let zB0 : TSimplex B (p + 1) →₀ ℤ := zB - tBoundary B (p + 1) wB
  have hzB0_cyc : tBoundary B p zB0 = 0 := by
    dsimp only [zB0]
    rw [map_sub, hzB_cyc, ← LinearMap.comp_apply, tBoundary_comp_tBoundary, LinearMap.zero_apply,
      sub_self]
  let wLift : SplitUnimBisimplex R N (p + 2) 1 →₀ ℤ :=
    Finsupp.lmapDomain ℤ ℤ (rowLift u (p + 2)) (Finsupp.lmapDomain ℤ ℤ (eqv (p + 2)) wB)
  have hsplit_u : Finsupp.lmapDomain ℤ ℤ (rowLift u (p + 1)) (rowProj u (p + 1) y) =
      biHoriz R N (p + 1) 1 wLift +
        Finsupp.lmapDomain ℤ ℤ (rowLift u (p + 1)) (Finsupp.lmapDomain ℤ ℤ (eqv (p + 1)) zB0) := by
    have heqv_cancel : Finsupp.lmapDomain ℤ ℤ (eqv (p + 1)) zB = rowProj u (p + 1) y := by
      dsimp only [zB]
      change (Finsupp.lmapDomain ℤ ℤ (eqv (p + 1))).comp
        (Finsupp.lmapDomain ℤ ℤ (eqv (p + 1)).symm) (rowProj u (p + 1) y) = _
      rw [← Finsupp.lmapDomain_comp, Equiv.self_comp_symm, Finsupp.lmapDomain_id,
        LinearMap.id_apply]
    dsimp only [wLift, zB0]
    rw [← LinearMap.comp_apply (biHoriz R N (p + 1) 1), rowLift_comm u (p + 1),
      LinearMap.comp_apply, ← LinearMap.comp_apply (tBoundary (rowFiber u.1 u.2) (p + 1)),
      hcomm_to (p + 1), LinearMap.comp_apply, map_sub, map_sub, heqv_cancel]
    abel
  rw [hsplit_u, map_add, ← LinearMap.comp_apply, biVert_comp_biHoriz, LinearMap.comp_apply]
  refine Submodule.add_mem _ ⟨biVert R N (p + 2) 0 wLift, rfl⟩ ?_
  let vStar : Fin N → R := g⁻¹.val *ᵥ Pi.single ⟨0, by omega⟩ 1
  let wStar : Fin N → R := g.val.transpose *ᵥ Pi.single ⟨0, by omega⟩ 1
  have hvwStar : wStar ⬝ᵥ vStar = 1 := by
    rw [← dotProduct_gl_act g]
    dsimp only [vStar, wStar]
    rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]
  let dropU : ∀ k, TSimplex (goodSub B Good) k → SplitUnimBisimplex R N k 0 := fun k σ ↦
    biFaceV 0 (rowLift u k (eqv k ⟨σ.1, σ.2.2⟩))
  let coneZero : ∀ k, TSimplex (goodSub B Good) k → SplitUnimBisimplex R N (k + 1) 0 := fun k σ ↦
    let x := dropU k σ
    let sf' : SplitUnimodularFrame (k + 1) N R :=
      { cols := Fin.cons vStar x.sf.cols
        rows := Fin.cons wStar x.sf.rows
        biorthogonal := fun a b ↦ by
          have hsN : 1 + (N - 1) = N := by omega
          have hcol0 : ∀ i : Fin k, (g.val *ᵥ x.sf.cols i) ⟨0, by omega⟩ = 0 := fun i ↦ by
            have hgood_i : (σ.1 i).2 = 0 := σ.2.1 i
            change (g.val *ᵥ (g⁻¹.val *ᵥ ((Fin.addCases (σ.1 i).2 (σ.1 i).1.1 :
              Fin (1 + (N - 1)) → R) ∘ Fin.cast hsN.symm))) ⟨0, by omega⟩ = 0
            rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
            have hc : Fin.cast hsN.symm ⟨0, by omega⟩ = Fin.castAdd (N - 1) 0 := Fin.ext rfl
            simp [hc, Fin.addCases_left, hgood_i]
          have hrow0 : ∀ i : Fin k, ((g⁻¹).val.transpose *ᵥ x.sf.rows i) ⟨0, by omega⟩ = 0 :=
            fun i ↦ by
              change ((g⁻¹).val.transpose *ᵥ (g.val.transpose *ᵥ
                ((Fin.addCases (0 : Fin 1 → R) (σ.1 i).1.2 : Fin (1 + (N - 1)) → R) ∘
                  Fin.cast hsN.symm))) ⟨0, by omega⟩ = 0
              rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv,
                Matrix.transpose_one, Matrix.one_mulVec]
              have hc : Fin.cast hsN.symm ⟨0, by omega⟩ = Fin.castAdd (N - 1) 0 := Fin.ext rfl
              simp [hc, Fin.addCases_left]
          refine Fin.cases (Fin.cases ?_ fun b' ↦ ?_) (fun a' ↦ Fin.cases ?_ fun b' ↦ ?_) a b
          · simp only [Fin.cons_zero, ↓reduceIte]
            exact hvwStar
          · simp only [Fin.cons_zero, Fin.cons_succ, (Fin.succ_ne_zero b').symm, ↓reduceIte]
            change wStar ⬝ᵥ x.sf.cols b' = 0
            rw [← dotProduct_gl_act g]
            dsimp only [wStar]
            rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
              Matrix.one_mulVec]
            simpa [dotProduct, Pi.single_apply] using hcol0 b'
          · simp only [Fin.cons_succ, Fin.cons_zero, Fin.succ_ne_zero, ↓reduceIte]
            change x.sf.rows a' ⬝ᵥ vStar = 0
            rw [← dotProduct_gl_act g]
            dsimp only [vStar]
            rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
            simpa [dotProduct, Pi.single_apply] using hrow0 a'
          · simpa only [Fin.cons_succ, Fin.succ_inj] using x.sf.biorthogonal a' b' }
    ⟨sf', Fin.elim0, fun _ b ↦ Fin.elim0 b, ⟨sf'.rows, fun a b ↦ by
      have hb : b = Fin.castAdd 0 b := Fin.ext rfl
      conv_lhs => rw [hb]
      simp only [Fin.addCases_left]
      exact sf'.biorthogonal a b⟩⟩
  let zG : TSimplex (goodSub B Good) (p + 1) →₀ ℤ :=
    Finsupp.lsum ℤ (fun σ : TSimplex B (p + 1) ↦
      if h : ∀ j : Fin (p + 1), σ.1 j ∈ Good then
        Finsupp.lsingle (R := ℤ) (⟨σ.1, h, σ.2⟩ : TSimplex (goodSub B Good) (p + 1))
      else 0) zB0
  let incB : ∀ k, TSimplex (goodSub B Good) k → TSimplex B k := fun _ σ ↦ ⟨σ.1, σ.2.2⟩
  have hIzG : Finsupp.lmapDomain ℤ ℤ (incB (p + 1)) zG = zB0 := by
    dsimp only [zG]
    conv_rhs => rw [← Finsupp.sum_single zB0]
    rw [Finsupp.lsum_apply, Finsupp.sum, Finsupp.sum]
    refine (map_sum (Finsupp.lmapDomain ℤ ℤ (incB (p + 1))) _ _).trans
      (Finset.sum_congr rfl fun σ hσ ↦ ?_)
    split_ifs with hgood
    · let σG : TSimplex (goodSub B Good) (p + 1) := ⟨σ.1, hgood, σ.2⟩
      exact (Finsupp.lmapDomain_apply ℤ ℤ (incB (p + 1)) (Finsupp.single σG (zB0 σ))).trans
        ((Finsupp.mapDomain_single (f := incB (p + 1)) (a := σG) (b := zB0 σ)).trans rfl)
    · exact absurd (hwB σ hσ) hgood
  have hcomm_inc : (Finsupp.lmapDomain ℤ ℤ (incB p)).comp (tBoundary (goodSub B Good) p) =
      (tBoundary B p).comp (Finsupp.lmapDomain ℤ ℤ (incB (p + 1))) := by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.comp_apply, tBoundary_single, map_sum, LinearMap.map_smul,
      Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rfl
  have hzG_cyc : tBoundary (goodSub B Good) p zG = 0 := by
    have hinc_inj : Function.Injective (incB p) := fun a b hab ↦
      Subtype.ext (congrArg (fun x : TSimplex B p ↦ x.1) hab)
    apply Finsupp.mapDomain_injective hinc_inj
    change Finsupp.lmapDomain ℤ ℤ (incB p) (tBoundary (goodSub B Good) p zG) =
      Finsupp.lmapDomain ℤ ℤ (incB p) 0
    rw [map_zero, ← LinearMap.comp_apply, hcomm_inc, LinearMap.comp_apply, hIzG, hzB0_cyc]
  have hcontract : (biHoriz R N (p + 1) 0).comp (Finsupp.lmapDomain ℤ ℤ (coneZero (p + 1))) +
      (Finsupp.lmapDomain ℤ ℤ (coneZero p)).comp (tBoundary (goodSub B Good) p) =
      Finsupp.lmapDomain ℤ ℤ (dropU (p + 1)) := by
    refine Finsupp.lhom_ext fun σ c ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.comp_apply, biHoriz_single, tBoundary_single,
      map_sum, LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, one_smul]
    have h0 : biFaceH 0 (coneZero (p + 1) σ) = dropU (p + 1) σ :=
      SplitUnimBisimplex.ext (by
        ext a m
        · rfl
        · rfl) (funext fun a ↦ Fin.elim0 a)
    have hs : ∀ j : Fin (p + 1), biFaceH j.succ (coneZero (p + 1) σ) =
        coneZero p (tFace (goodSub B Good) j σ) := fun j ↦
      SplitUnimBisimplex.ext (by
        ext a m
        · refine Fin.cases ?_ (fun a' ↦ ?_) a
          · exact (congrFun (splitFrameFace_cols j.succ (coneZero (p + 1) σ).sf 0) m).trans rfl
          · exact (congrFun (splitFrameFace_cols j.succ (coneZero (p + 1) σ).sf a'.succ) m).trans
              (by
                simp only [coneZero, dropU, biFaceV, rowLift, eqv, rowFiberBlowupData, tFace_val,
                  Fin.succ_succAbove_succ, Fin.cons_succ]
                rfl)
        · refine Fin.cases ?_ (fun a' ↦ ?_) a
          · exact (congrFun (splitFrameFace_rows j.succ (coneZero (p + 1) σ).sf 0) m).trans rfl
          · exact (congrFun (splitFrameFace_rows j.succ (coneZero (p + 1) σ).sf a'.succ) m).trans
              (by
                simp only [coneZero, dropU, biFaceV, rowLift, eqv, rowFiberBlowupData, tFace_val,
                  Fin.succ_succAbove_succ, Fin.cons_succ]
                rfl))
        (funext fun a ↦ Fin.elim0 a)
    rw [h0, add_assoc]
    have hcancel : (∑ j : Fin (p + 1),
        (-1 : ℤ) ^ ((j.succ : Fin (p + 2)) : ℕ) •
          Finsupp.single (biFaceH j.succ (coneZero (p + 1) σ)) c) +
        ∑ j : Fin (p + 1), (-1 : ℤ) ^ (j : ℕ) •
          Finsupp.single (coneZero p (tFace (goodSub B Good) j σ)) c = 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [hs j, Fin.val_succ, pow_succ, ← add_smul]
      exact (congrArg (· • _) (by ring)).trans (zero_smul _ _)
    rw [hcancel, add_zero]
  have hdrop_eq : Finsupp.lmapDomain ℤ ℤ (dropU (p + 1)) zG =
      biVert R N (p + 1) 0 (Finsupp.lmapDomain ℤ ℤ (rowLift u (p + 1))
        (Finsupp.lmapDomain ℤ ℤ (eqv (p + 1)) zB0)) := by
    rw [← hIzG]
    have hlin : Finsupp.lmapDomain ℤ ℤ (dropU (p + 1)) =
        (biVert R N (p + 1) 0).comp ((Finsupp.lmapDomain ℤ ℤ (rowLift u (p + 1))).comp
          ((Finsupp.lmapDomain ℤ ℤ (eqv (p + 1))).comp
            (Finsupp.lmapDomain ℤ ℤ (incB (p + 1))))) := by
      refine Finsupp.lhom_ext fun σ c ↦ ?_
      simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        biVert_single]
      rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]
    exact LinearMap.congr_fun hlin zG
  refine ⟨Finsupp.lmapDomain ℤ ℤ (coneZero (p + 1)) zG, ?_⟩
  have hc := LinearMap.congr_fun hcontract zG
  simp only [LinearMap.add_apply, LinearMap.comp_apply] at hc
  rw [hzG_cyc, map_zero, add_zero, hdrop_eq] at hc
  exact hc

/-! ### 3. Inductive Bicomplex Staircase Chase -/

private theorem splitTupleComplex_tExact {R : Type u} [CommRing R] [Ring.HasStableRange 2 R] :
    ∀ (N : ℕ) (k : ℕ), 2 * k + 1 ≤ N → TExact (splitTupleComplex R N) k := by
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro k hkN
    cases k with
    | zero =>
      exact tExact_zero_of_nonempty _
        ⟨splitTupleEquiv.symm (tailStdSplitFrame 1 N R (by omega))⟩
    | succ p =>
      cases p with
      | zero => exact splitFrame_connected_rank_three (by omega)
      | succ q =>
        let p : ℕ := q + 1
        have hp : 1 ≤ p := Nat.succ_le_succ (Nat.zero_le q)
        have hpN : 2 * p + 3 ≤ N := hkN
        intro z hz
        let toBi0 : ∀ m, TSimplex (splitTupleComplex R N) m → SplitUnimBisimplex R N m 0 :=
          fun _ σ ↦
            ⟨splitTupleEquiv σ, Fin.elim0, fun _ b ↦ Fin.elim0 b,
              ⟨(splitTupleEquiv σ).rows, fun a b ↦ by
                have hb : b = Fin.castAdd 0 b := Fin.ext rfl
                conv_lhs => rw [hb]
                simp only [Fin.addCases_left]
                exact (splitTupleEquiv σ).biorthogonal a b⟩⟩
        let ofBi0 : ∀ m, SplitUnimBisimplex R N m 0 → TSimplex (splitTupleComplex R N) m :=
          fun _ x ↦ splitTupleEquiv.symm x.sf
        have hcomm_to0 : ∀ m, (biHoriz R N m 0).comp (Finsupp.lmapDomain ℤ ℤ (toBi0 (m + 1))) =
            (Finsupp.lmapDomain ℤ ℤ (toBi0 m)).comp (tBoundary (splitTupleComplex R N) m) :=
          fun m ↦ by
            refine Finsupp.lhom_ext fun σ c ↦ ?_
            simp only [LinearMap.comp_apply, biHoriz_single, tBoundary_single,
              map_sum, LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
            rfl
        have hcomm_of0 : ∀ m, (tBoundary (splitTupleComplex R N) m).comp
            (Finsupp.lmapDomain ℤ ℤ (ofBi0 (m + 1))) =
            (Finsupp.lmapDomain ℤ ℤ (ofBi0 m)).comp (biHoriz R N m 0) := fun m ↦ by
          refine Finsupp.lhom_ext fun x c ↦ ?_
          simp only [LinearMap.comp_apply, biHoriz_single, tBoundary_single,
            map_sum, LinearMap.map_smul, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
          rfl
        let z0 : SplitUnimBisimplex R N (p + 1) 0 →₀ ℤ :=
          Finsupp.lmapDomain ℤ ℤ (toBi0 (p + 1)) z
        have hz0 : biHoriz R N p 0 z0 = 0 := by
          dsimp only [z0]
          rw [← LinearMap.comp_apply, hcomm_to0, LinearMap.comp_apply, hz, map_zero]
        have hcol_sweep : ∀ s : ℕ, (hs : s ≤ p + 1) →
            ∃ Y : (j : Fin (s + 1)) → SplitUnimBisimplex R N (p + 1 - j.1) (j.1 + 1) →₀ ℤ,
              biVert R N (p + 1) 0 (Y 0) = z0 ∧
              ∀ (j : Fin s),
                biVert R N (p + 1 - (j.1 + 1)) (j.1 + 1) (Y j.succ) =
                  biHoriz R N (p + 1 - (j.1 + 1)) (j.1 + 1)
                    (biCast (fin_castSucc_sub hs j) rfl (Y j.castSucc)) := by
          intro s
          induction s with
          | zero =>
            intro _
            obtain ⟨y0, hy0⟩ := (biVert_exact (R := R) (N := N) (r := p + 1) (s := 0)
              (Or.inr (by omega)) (by omega)).1 rfl z0
            refine ⟨fun j ↦
              biCast (by
                have := Nat.lt_one_iff.mp j.2
                omega)
                (by
                  have := Nat.lt_one_iff.mp j.2
                  omega) y0, ?_, fun j ↦ Fin.elim0 j⟩
            simpa [biCast_rfl] using hy0
          | succ s' ihs =>
            intro hs'
            obtain ⟨Yprev, hY0, hYstep⟩ := ihs (by omega)
            let prev' : SplitUnimBisimplex R N ((p + 1 - (s' + 1)) + 1) (s' + 1) →₀ ℤ :=
              biCast (fin_last_sub hs') rfl (Yprev (Fin.last s'))
            let target : SplitUnimBisimplex R N (p + 1 - (s' + 1)) (s' + 1) →₀ ℤ :=
              biHoriz R N (p + 1 - (s' + 1)) (s' + 1) prev'
            have htarget_cyc : biVert R N (p + 1 - (s' + 1)) s' target = 0 := by
              dsimp only [target]
              rw [← LinearMap.comp_apply, biVert_comp_biHoriz, LinearMap.comp_apply]
              have hbv : ∀ (k : ℕ) (hk : k + 1 ≤ p + 1)
                  (Yp : (j : Fin (k + 1)) →
                    SplitUnimBisimplex R N (p + 1 - j.1) (j.1 + 1) →₀ ℤ),
                  biVert R N (p + 1) 0 (Yp 0) = z0 →
                  (∀ j : Fin k, biVert R N (p + 1 - (j.1 + 1)) (j.1 + 1) (Yp j.succ) =
                    biHoriz R N (p + 1 - (j.1 + 1)) (j.1 + 1)
                      (biCast (fin_castSucc_sub (by omega) j) rfl (Yp j.castSucc))) →
                  biHoriz R N (p + 1 - (k + 1)) k (biVert R N ((p + 1 - (k + 1)) + 1) k
                    (biCast (fin_last_sub hk) rfl (Yp (Fin.last k)))) = 0 := by
                intro k hk Yp hYp0 hYpstep
                cases k with
                | zero =>
                  change biHoriz R N p 0 (biVert R N (p + 1) 0 (Yp 0)) = 0
                  rw [hYp0, hz0]
                | succ s'' =>
                  have hstep_last := hYpstep (Fin.last s'')
                  have hcast_v : biVert R N ((p + 1 - (s'' + 1 + 1)) + 1) (s'' + 1)
                      (biCast (fin_last_sub hk) rfl (Yp (Fin.last (s'' + 1)))) =
                      biCast (by
                          simp only [Fin.val_last]
                          omega) (by simp)
                        (biVert R N (p + 1 - ((Fin.last s'').1 + 1)) ((Fin.last s'').1 + 1)
                          (Yp (Fin.last s'').succ)) := by
                    rw [biCast_biVert]
                    exact congrArg (biVert R N _ _) (biCast_dep Yp (Fin.ext rfl) _ _ _ _)
                  rw [hcast_v, hstep_last, biCast_biHoriz, biCast_biCast,
                    ← LinearMap.comp_apply, biHoriz_comp_biHoriz, LinearMap.zero_apply]
              exact hbv s' hs' Yprev hY0 hYstep
            have hr_cond : p + 1 - (s' + 1) = 0 ∨ p + 1 - (s' + 1) + 2 ≤ N :=
              if h0 : p + 1 - (s' + 1) = 0 then Or.inl h0 else Or.inr (by omega)
            obtain ⟨ynext, hynext⟩ := (biVert_exact (R := R) (N := N) (r := p + 1 - (s' + 1))
              (s := s' + 1) hr_cond (by omega)).2 s' rfl target htarget_cyc
            let Ynext : (j : Fin (s' + 1 + 1)) →
                SplitUnimBisimplex R N (p + 1 - j.1) (j.1 + 1) →₀ ℤ := Fin.snoc Yprev ynext
            refine ⟨Ynext, ?_, fun j ↦ ?_⟩
            · simpa [Ynext, Fin.snoc_castSucc] using hY0
            · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
              · simpa [Ynext, Fin.snoc_last, Fin.snoc_castSucc, target, prev'] using hynext
              · have hsnoc : Ynext j'.castSucc.succ = Yprev j'.succ := by
                  have h1 : Ynext j'.castSucc.succ = Ynext j'.succ.castSucc :=
                    biCast_dep Ynext (Fin.ext rfl) rfl rfl rfl rfl
                  rw [h1]
                  exact Fin.snoc_castSucc (α := fun i : Fin (s' + 1 + 1) ↦
                    SplitUnimBisimplex R N (p + 1 - i.1) (i.1 + 1) →₀ ℤ) ynext Yprev j'.succ
                simpa [Ynext, Fin.snoc_castSucc, hsnoc] using hYstep j'
        obtain ⟨Y, hY0, hYstep⟩ := hcol_sweep (p + 1) le_rfl
        have hfin_sub : ∀ {r : ℕ}, r ≤ p + 1 → ∀ (hlt : p + 1 - r < p + 2),
            p + 1 - (⟨p + 1 - r, hlt⟩ : Fin (p + 2)).1 = r := fun _ _ ↦ by
          dsimp only
          omega
        have hrow_sweep : ∀ r : ℕ, (hr : r ≤ p + 1) →
            ∃ x : SplitUnimBisimplex R N r (p + 2 - r) →₀ ℤ,
              (∀ r', (hr' : r = r' + 1) →
                biHoriz R N r' (p + 2 - r) (biCast hr' rfl x) = 0) ∧
              biVert R N r (p + 1 - r) (biCast rfl (by omega : p + 2 - r = p + 1 - r + 1) x) =
                biVert R N r (p + 1 - r)
                  (biCast (hfin_sub hr (by omega)) rfl (Y ⟨p + 1 - r, by omega⟩)) := by
          intro r
          induction r with
          | zero =>
            intro _
            refine ⟨biCast (hfin_sub (Nat.zero_le (p + 1)) (by omega)) rfl
                (Y ⟨p + 1 - 0, by omega⟩),
              fun _ h ↦ absurd h (Nat.zero_ne_add_one _), ?_⟩
            rw [biCast_biCast]
          | succ r' ihr =>
            intro hr'
            obtain ⟨xprev, hxprev_cyc, hxprev_vert⟩ := ihr (by omega)
            have hIH_sub : ∀ d M, M ≤ N - (p + 2 - r') → 2 * d + 1 ≤ M →
                TExact (splitTupleComplex R M) d := fun d M hM hdM ↦ ih M (by omega) d hdM
            have hex_w : ∃ w : SplitUnimBisimplex R N (r' + 1) (p + 2 - r') →₀ ℤ,
                biHoriz R N r' (p + 2 - r') w = xprev := by
              cases r' with
              | zero =>
                exact (biHoriz_exact (R := R) (N := N) (r := 0) (s := p + 2)
                  (by omega) (by omega) hIH_sub).1 rfl xprev
              | succ r'' =>
                exact (biHoriz_exact (R := R) (N := N) (r := r'' + 1) (s := p + 2 - (r'' + 1))
                  (by omega) (by omega) hIH_sub).2 r'' rfl xprev (hxprev_cyc r'' rfl)
            obtain ⟨w, hw⟩ := hex_w
            let yCur : SplitUnimBisimplex R N (r' + 1) (p + 2 - (r' + 1)) →₀ ℤ :=
              biCast (hfin_sub hr' (by omega)) (fin_succ_sub_val hr' (by omega))
                (Y ⟨p + 1 - (r' + 1), by omega⟩)
            let wVert : SplitUnimBisimplex R N (r' + 1) (p + 2 - (r' + 1)) →₀ ℤ :=
              biVert R N (r' + 1) (p + 2 - (r' + 1))
                (biCast rfl (by omega : p + 2 - r' = p + 2 - (r' + 1) + 1) w)
            refine ⟨yCur - wVert, fun r'' hr'' ↦ ?_, ?_⟩
            · have hr''_eq : r'' = r' := Nat.succ.inj hr''.symm
              subst r''
              rw [biCast_rfl, map_sub]
              have hbw : biHoriz R N r' (p + 2 - (r' + 1)) wVert =
                  biVert R N r' (p + 2 - (r' + 1))
                    (biCast rfl (by omega : p + 2 - r' = p + 2 - (r' + 1) + 1) xprev) := by
                dsimp only [wVert]
                rw [← LinearMap.comp_apply, ← biVert_comp_biHoriz, LinearMap.comp_apply,
                  ← biCast_biHoriz rfl (by omega : p + 2 - r' = p + 2 - (r' + 1) + 1) w, hw]
              rw [hbw]
              let idx : Fin (p + 1) := ⟨p + 1 - (r' + 1), by omega⟩
              have hstep_j := hYstep idx
              have hby : biHoriz R N r' (p + 2 - (r' + 1)) yCur =
                  biVert R N r' (p + 2 - (r' + 1))
                    (biCast (hfin_sub (by omega) (by omega)) (by
                        dsimp only
                        omega) (Y ⟨p + 1 - r', by omega⟩)) := by
                have h3 : idx.succ = ⟨p + 1 - r', by omega⟩ := Fin.ext (by
                  dsimp only [Fin.succ, idx]
                  omega)
                dsimp only [yCur]
                have hcast_h : biHoriz R N r' (p + 2 - (r' + 1))
                    (biCast (hfin_sub hr' (by omega)) (fin_succ_sub_val hr' (by omega))
                      (Y ⟨p + 1 - (r' + 1), by omega⟩)) =
                    biCast (by
                        dsimp only [idx]
                        omega)
                      (by
                        dsimp only [idx]
                        omega)
                      (biHoriz R N (p + 1 - (idx.1 + 1)) (idx.1 + 1)
                        (biCast (fin_castSucc_sub le_rfl idx) rfl (Y idx.castSucc))) := by
                  rw [biCast_biHoriz, biCast_biCast]
                  exact congrArg (biHoriz R N r' (p + 2 - (r' + 1))) (biCast_dep Y rfl _ _ _ _)
                rw [hcast_h, ← hstep_j, biCast_biVert]
                exact congrArg (biVert R N r' (p + 2 - (r' + 1))) (biCast_dep Y h3 _ _ _ _)
              have hprev_v : biVert R N r' (p + 2 - (r' + 1))
                    (biCast rfl (by omega : p + 2 - r' = p + 2 - (r' + 1) + 1) xprev) =
                  biVert R N r' (p + 2 - (r' + 1))
                    (biCast (hfin_sub (by omega) (by omega)) (by
                        dsimp only
                        omega) (Y ⟨p + 1 - r', by omega⟩)) := by
                have hcast := congrArg
                  (biCast rfl (by omega : p + 1 - r' = p + 2 - (r' + 1))) hxprev_vert
                rw [biCast_biVert, biCast_biVert, biCast_biCast, biCast_biCast] at hcast
                exact hcast
              rw [hby, hprev_v, sub_self]
            · rw [biCast_sub, map_sub]
              have hvv0 : biVert R N (r' + 1) (p + 1 - (r' + 1))
                  (biCast rfl (by omega : p + 2 - (r' + 1) = p + 1 - (r' + 1) + 1) wVert) = 0 := by
                dsimp only [wVert]
                rw [biCast_biVert rfl (by omega : p + 2 - (r' + 1) = p + 1 - (r' + 1) + 1),
                  biCast_biCast, ← LinearMap.comp_apply, biVert_comp_biVert, LinearMap.zero_apply]
              rw [hvv0, sub_zero]
              dsimp only [yCur]
              rw [biCast_biCast]
        obtain ⟨xFinal, hxFinal_cyc, hxFinal_vert⟩ := hrow_sweep (p + 1) le_rfl
        let x1 : SplitUnimBisimplex R N (p + 1) 1 →₀ ℤ :=
          biCast rfl (by omega : p + 2 - (p + 1) = 1) xFinal
        have hx1_cyc : biHoriz R N p 1 x1 = 0 := by
          dsimp only [x1]
          have hcyc := hxFinal_cyc p rfl
          rw [biCast_rfl] at hcyc
          rw [← biCast_biHoriz rfl (by omega : p + 2 - (p + 1) = 1) xFinal, hcyc]
          exact biCast_zero _ _
        have hx1_vert : biVert R N (p + 1) 0 x1 = z0 := by
          have hcast := congrArg (biCast rfl (by omega : p + 1 - (p + 1) = 0)) hxFinal_vert
          rw [biCast_biVert, biCast_biVert, biCast_biCast, biCast_biCast] at hcast
          have h0 : (⟨p + 1 - (p + 1), by omega⟩ : Fin (p + 2)) = 0 := Fin.ext (by simp)
          have hY_eq := biCast_dep Y h0 (hfin_sub (le_refl (p + 1)) (by omega))
            (by
              dsimp only
              omega : (⟨p + 1 - (p + 1), by omega⟩ : Fin (p + 2)).1 + 1 = 0 + 1) rfl rfl
          change _ = Y 0 at hY_eq
          rw [hY_eq, hY0] at hcast
          exact hcast
        obtain ⟨w0, hw0⟩ := biVert_one_mem_range_biHoriz hp hpN
          (fun d M hM hdM ↦ ih M hM d hdM) x1 hx1_cyc
        rw [hx1_vert] at hw0
        refine ⟨Finsupp.lmapDomain ℤ ℤ (ofBi0 (p + 2)) w0, ?_⟩
        rw [← LinearMap.comp_apply, hcomm_of0, LinearMap.comp_apply, hw0]
        dsimp only [z0]
        change (Finsupp.lmapDomain ℤ ℤ (ofBi0 (p + 1))).comp
          (Finsupp.lmapDomain ℤ ℤ (toBi0 (p + 1))) z = z
        rw [← Finsupp.lmapDomain_comp, show ofBi0 (p + 1) ∘ toBi0 (p + 1) = id from
          funext fun σ ↦ splitTupleEquiv.symm_apply_apply σ, Finsupp.lmapDomain_id,
          LinearMap.id_apply]

/-! ### 4. Public Split-Frame Acyclicity Theorems, Categorical Homology, and Witnesses -/

/-- Surjectivity of the rank-`N` split-frame augmentation `splitFrameBoundary 0 N R` for `1 ≤ N`
(`\label{thm:hs-sfa-exact}`). -/
theorem splitFrameBoundary_surjective_zero (R : Type u) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    Function.Surjective (splitFrameBoundary 0 N R) := by
  intro y
  let e0 : SplitUnimodularFrame 0 N R := emptySplitFrame N R
  let u1 : SplitUnimodularFrame 1 N R := tailStdSplitFrame 1 N R hN
  refine ⟨Finsupp.single u1 (y e0), ?_⟩
  apply (splitFrameZeroChainEquiv N R).injective
  change (splitFrameZeroChainEquiv N R).toLinearMap
    (splitFrameBoundary 0 N R (Finsupp.single u1 (y e0))) = splitFrameZeroChainEquiv N R y
  rw [← LinearMap.comp_apply, ← splitFrameAugment_eq_zeroEquiv_comp_boundary,
    SplitFrameComplex.splitFrameAugment_single]
  rfl

/-- **Charney–van der Kallen High Acyclicity of Split Unimodular Frames (Linear Form)**:
over any commutative ring `R` with `Ring.HasStableRange 2 R`,
`ker(splitFrameBoundary p N R) = range(splitFrameBoundary (p + 1) N R)` whenever `2 * p + 3 ≤ N`
(`\label{thm:hs-sfa-exact}`). -/
theorem ker_splitFrameBoundary_eq_range (R : Type u) [CommRing R] [Ring.HasStableRange 2 R]
    {p N : ℕ} (hpN : 2 * p + 3 ≤ N) :
    LinearMap.ker (splitFrameBoundary p N R) =
      LinearMap.range (splitFrameBoundary (p + 1) N R) := by
  refine le_antisymm ?_ ?_
  · intro z hz
    have hex : TExact (splitTupleComplex R N) (p + 1) :=
      splitTupleComplex_tExact N (p + 1) hpN
    let zT : TSimplex (splitTupleComplex R N) (p + 1) →₀ ℤ :=
      Finsupp.lmapDomain ℤ ℤ splitTupleEquiv.symm z
    have hinv_eq : Finsupp.lmapDomain ℤ ℤ splitTupleEquiv zT = z := by
      dsimp only [zT]
      change (Finsupp.lmapDomain ℤ ℤ splitTupleEquiv).comp
        (Finsupp.lmapDomain ℤ ℤ splitTupleEquiv.symm) z = z
      rw [← Finsupp.lmapDomain_comp, Equiv.self_comp_symm, Finsupp.lmapDomain_id,
        LinearMap.id_apply]
    have hzT : tBoundary (splitTupleComplex R N) p zT = 0 := by
      apply Finsupp.mapDomain_injective splitTupleEquiv.injective
      change Finsupp.lmapDomain ℤ ℤ splitTupleEquiv (tBoundary (splitTupleComplex R N) p zT) =
        Finsupp.lmapDomain ℤ ℤ splitTupleEquiv 0
      rw [map_zero, ← LinearMap.comp_apply, splitTuple_boundary_comm, LinearMap.comp_apply,
        hinv_eq, LinearMap.mem_ker.mp hz]
    obtain ⟨yT, hyT⟩ := hex zT hzT
    refine ⟨Finsupp.lmapDomain ℤ ℤ splitTupleEquiv yT, ?_⟩
    rw [← LinearMap.comp_apply, ← splitTuple_boundary_comm, LinearMap.comp_apply, hyT, hinv_eq]
  · rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply, splitFrameBoundary_comp_boundary,
      LinearMap.zero_apply]

/-- **Charney–van der Kallen High Acyclicity of `splitFrameChainComplex` (Categorical Form)**:
over any commutative ring `R` with `Ring.HasStableRange 2 R`,
`Limits.IsZero ((splitFrameChainComplex R N).homology k)` whenever `2 * k + 1 ≤ N`
(`\label{thm:hs-sfa-categorical}`). -/
theorem isZero_splitFrameChainComplex_homology (R : Type) [CommRing R] [Ring.HasStableRange 2 R]
    {k N : ℕ} (hkN : 2 * k + 1 ≤ N) :
    Limits.IsZero ((splitFrameChainComplex R N).homology k) := by
  have hd_eq : ∀ m, (splitFrameChainComplex R N).d (m + 1) m = splitFrameBoundaryRep R N m :=
    fun m ↦ ChainComplex.of_d _ _ _
  have hex : (splitFrameChainComplex R N).ExactAt k := by
    cases k with
    | zero =>
      rw [HomologicalComplex.exactAt_iff' _ 1 0 0 (by simp) (by simp)]
      rw [← ShortComplex.exact_map_iff_of_faithful
        (F := forget₂ (Rep ℤ (GL (Fin N) R)) (ModuleCat ℤ))]
      rw [ShortComplex.moduleCat_exact_iff]
      intro x _
      obtain ⟨y, hy⟩ := splitFrameBoundary_surjective_zero R hkN x
      refine ⟨y, ?_⟩
      change ((splitFrameChainComplex R N).d 1 0).hom y = x
      rw [hd_eq 0]
      exact hy
    | succ p =>
      rw [HomologicalComplex.exactAt_iff' _ (p + 2) (p + 1) p (by simp) (by simp)]
      rw [← ShortComplex.exact_map_iff_of_faithful
        (F := forget₂ (Rep ℤ (GL (Fin N) R)) (ModuleCat ℤ))]
      rw [ShortComplex.moduleCat_exact_iff]
      intro x hx
      have hx' : splitFrameBoundary p N R x = 0 := by
        change ((splitFrameChainComplex R N).d (p + 1) p).hom x = 0 at hx
        rwa [hd_eq p] at hx
      have hmem : x ∈ LinearMap.range (splitFrameBoundary (p + 1) N R) := by
        rw [← ker_splitFrameBoundary_eq_range R hkN]
        exact hx'
      obtain ⟨y, hy⟩ := hmem
      refine ⟨y, ?_⟩
      change ((splitFrameChainComplex R N).d (p + 2) (p + 1)).hom y = x
      rw [hd_eq (p + 1)]
      exact hy
  exact hex.isZero_homology

/-- **Dedekind Domain Specialization**: for every Dedekind domain `R` (and in particular every
number-field ring of integers `𝓞 F`), `splitFrameChainComplex R N` is acyclic in all degrees `k`
with `2 * k + 1 ≤ N` (`\label{cor:hs-sfa-dedekind}`). -/
theorem isZero_splitFrameChainComplex_homology_dedekind (R : Type) [CommRing R]
    [IsDedekindDomain R] {k N : ℕ} (hkN : 2 * k + 1 ≤ N) :
    Limits.IsZero ((splitFrameChainComplex R N).homology k) := by
  have : Ring.HasStableRange 2 R := hasStableRange_two_of_isDedekindDomain R
  exact isZero_splitFrameChainComplex_homology R hkN

/-- **Number-Field Ring of Integers Specialization**: for every number field `F`,
`splitFrameChainComplex (𝓞 F) N` is acyclic in all degrees `k` with `2 * k + 1 ≤ N`
(`\label{cor:hs-sfa-dedekind}`). -/
theorem isZero_splitFrameChainComplex_homology_ringOfIntegers (F : Type) [Field F]
    [NumberField F] {k N : ℕ} (hkN : 2 * k + 1 ≤ N) :
    Limits.IsZero ((splitFrameChainComplex (𝓞 F) N).homology k) :=
  isZero_splitFrameChainComplex_homology_dedekind (𝓞 F) hkN

/-- **Ground and Sharpness Verification**: verifies high acyclicity over `ℤ`, `ℚ`, and
`GaussianInt` at the threshold `N = 3` (`k = 1`) and `N = 5` (`k = 2`), contrasted with rank-`2`
sharpness `ker(ε) ≠ range(∂_1)` (`\label{prop:hs-sfa-ground}`). -/
theorem splitFrameAcyclicity_ground_int_rat_gaussian :
    Limits.IsZero ((splitFrameChainComplex ℤ 3).homology 1) ∧
      Limits.IsZero ((splitFrameChainComplex ℤ 5).homology 2) ∧
      Limits.IsZero ((splitFrameChainComplex ℚ 3).homology 1) ∧
      LinearMap.ker (splitFrameBoundary 0 3 GaussianInt) =
        LinearMap.range (splitFrameBoundary 1 3 GaussianInt) ∧
      LinearMap.ker (splitFrameAugment 2 ℤ) ≠ LinearMap.range (splitFrameBoundary 1 2 ℤ) := by
  have : Ring.HasStableRange 2 GaussianInt := hasStableRange_two_of_isDedekindDomain GaussianInt
  exact ⟨isZero_splitFrameChainComplex_homology_dedekind ℤ (by omega),
    isZero_splitFrameChainComplex_homology_dedekind ℤ (by omega),
    isZero_splitFrameChainComplex_homology_dedekind ℚ (by omega),
    ker_splitFrameBoundary_eq_range GaussianInt (by omega),
    splitFrame_rank_two_not_acyclic ℤ⟩

end PaperLib.Algebra.KTheory.HomologicalStability.SplitFrameAcyclicity
