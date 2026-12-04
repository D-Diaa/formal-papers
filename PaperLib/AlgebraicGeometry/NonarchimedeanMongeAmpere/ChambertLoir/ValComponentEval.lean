module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ValLocalizationEval

import PaperLib.AlgebraicGeometry.Cohomology.ProjectiveFiniteness
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.CoherentMumford
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.FlatEuler
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.ChambertLoir.ProjOkaCoherence
import Mathlib.Algebra.Homology.Embedding.ExtendHomology
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.FinitePresentation
import TauCeti.AlgebraicGeometry.Cohomology.Cech.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.Cech.Linear
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Flat
import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Ordered.HomotopyEquiv

/-!
# Exact Component Evaluation of `valSnapperSheaf` on Top Special-Fiber Points

For a projective flat `Spec K°`-model `(𝒳, j)` of an integral proper `K`-variety `X` of
dimension `d` and a canonical biproduct decomposition `𝒬 ≃ ⨁ ξ, 𝒬_ξ` over
`topSpecialFiberPoints K X 𝒳 h𝒳`:
1. Proves global-section lifting `Γ(𝒳, M ⊗ ℋ^m) ↠ Γ(𝒳_s, fst^* (M ⊗ ℋ^m))`
   for `m ≫ 0` when `ℋ` is very ample over `K°`.
2. Constructs component-isolating sections `(M ξ, F ξ)` for `topSpecialFiberPoints`.
3. Proves the lower bound and hence exact equality
   `valSnapperSheaf K 𝒳 d 𝒬_ξ ht_ξ ℒs`
   `= (-Real.log ‖π‖) * mult(ξ) * specialFiberPtSnapper K 𝒳 hξ d ℒs`,
   first on very-ample diagonals via composition series of `𝒪_{𝒳_s, z_ξ}` and then on all
   tuples `ℒs : Fin d → InvertibleSheaf 𝒳` via
   `ValLocalization.symmetric_multilinear_eq_of_eq_on_veryAmple_diag`.
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace HomologicalComplex
open TauCeti TauCeti.CategoryTheory TauCeti.AlgebraicGeometry
open PaperLib.AlgebraicGeometry
open AlgebraicGeometry.ValEuler AlgebraicGeometry.ValSnapper AlgebraicGeometry.ValPositivity
open AlgebraicGeometry.ValVanishing AlgebraicGeometry.ValSerre
open AlgebraicGeometry.ValLocalization AlgebraicGeometry.ValLocalizationEval
open scoped BigOperators ZeroObject TensorProduct

namespace AlgebraicGeometry.ValComponentEval

section FwdDiffAux

/-- Forward difference operator `Δ^k f(n)` on sequences `f : ℕ → ℝ`. -/
@[expose] def fwdDiff : (ℕ → ℝ) → ℕ → ℕ → ℝ
  | f, 0, n => f n
  | f, k + 1, n => fwdDiff f k (n + 1) - fwdDiff f k n

@[simp] lemma fwdDiff_zero (f : ℕ → ℝ) (n : ℕ) : fwdDiff f 0 n = f n := rfl

@[simp] lemma fwdDiff_succ (f : ℕ → ℝ) (k n : ℕ) :
    fwdDiff f (k + 1) n = fwdDiff f k (n + 1) - fwdDiff f k n := rfl

lemma fwdDiff_sub (f g : ℕ → ℝ) :
    ∀ k n : ℕ, fwdDiff (fun m ↦ f m - g m) k n = fwdDiff f k n - fwdDiff g k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [fwdDiff_succ, fwdDiff_sub f g k (n + 1), fwdDiff_sub f g k n]
    ring

lemma fwdDiff_smul (c : ℝ) (f : ℕ → ℝ) :
    ∀ k n : ℕ, fwdDiff (fun m ↦ c * f m) k n = c * fwdDiff f k n
  | 0, _ => rfl
  | k + 1, n => by
    simp only [fwdDiff_succ, fwdDiff_smul c f k (n + 1), fwdDiff_smul c f k n]
    ring

private lemma fwdDiff_eventually_le_neg_of_pos_neg_aux (k : ℕ) (hk : 0 < k) (f : ℕ → ℝ)
    (C : ℝ) (hconst : ∀ n : ℕ, fwdDiff f k n = C) (hC : C < 0) :
    ∀ B : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n ≤ B := by
  induction k generalizing f C with
  | zero => exact (Nat.lt_irrefl 0 hk).elim
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk'
    · intro B
      have hstep : ∀ n : ℕ, f (n + 1) - f n = C := fun n ↦ hconst n
      have hbound : ∀ t : ℕ, f t = f 0 + (t : ℝ) * C := fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          have h1 := hstep t
          push_cast
          linarith
      have hC_pos : 0 < -C := neg_pos.mpr hC
      obtain ⟨M, hM⟩ := exists_nat_gt ((f 0 - B) / (-C))
      refine ⟨max M 1, fun n hn ↦ ?_⟩
      have hnM : M ≤ n := (le_max_left _ _).trans hn
      have h1 : f 0 - B < (M : ℝ) * (-C) := (div_lt_iff₀ hC_pos).mp hM
      have h2 : (M : ℝ) * (-C) ≤ (n : ℝ) * (-C) :=
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnM) hC_pos.le
      rw [hbound n]
      linarith
    · intro B
      let g : ℕ → ℝ := fun n ↦ fwdDiff f 1 n
      have hg_eq : ∀ j n : ℕ, fwdDiff g j n = fwdDiff f (j + 1) n := fun j ↦ by
        induction j with
        | zero => intro n; rfl
        | succ j ihj =>
          intro n
          simp only [fwdDiff_succ, ihj (n + 1), ihj n]
      have hg_const : ∀ n : ℕ, fwdDiff g k n = C := fun n ↦ (hg_eq k n).trans (hconst n)
      obtain ⟨N₀, hN₀⟩ := ih hk' g C hg_const hC (-1)
      obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (f N₀ - B))
      refine ⟨N₀ + M, fun n hn ↦ ?_⟩
      have hle : ∀ t : ℕ, f (N₀ + t) ≤ f N₀ - (t : ℝ) := fun t ↦ by
        induction t with
        | zero => simp
        | succ t iht =>
          have hgt : g (N₀ + t) ≤ -1 := hN₀ (N₀ + t) (Nat.le_add_right N₀ t)
          have hfstep : f (N₀ + (t + 1)) - f (N₀ + t) ≤ -1 := by
            simpa [g, Nat.add_assoc] using hgt
          push_cast
          linarith
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right N₀ M) hn)
      have hMt : M ≤ t := by omega
      have h1 : f N₀ - B ≤ (M : ℝ) := (le_max_right _ _).trans hM.le
      have h2 : (M : ℝ) ≤ (t : ℝ) := Nat.cast_le.mpr hMt
      linarith [hle t]

/-- If `Δ^k f` is constant `C` and `f(n) ≥ 0` for all sufficiently large `n`, then `C ≥ 0`. -/
lemma nonneg_of_fwdDiff_const_of_eventually_nonneg (k : ℕ) (f : ℕ → ℝ) (C : ℝ)
    (hconst : ∀ n : ℕ, fwdDiff f k n = C)
    (hev : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ f n) :
    0 ≤ C := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨N, hN⟩ := hev
    rw [← hconst N]
    exact hN N le_rfl
  · by_contra hlt
    push Not at hlt
    obtain ⟨N, hN⟩ := hev
    obtain ⟨N₀, hN₀⟩ := fwdDiff_eventually_le_neg_of_pos_neg_aux k hk f C hconst hlt (-1)
    have hpos := hN (max N N₀) (le_max_left _ _)
    have hneg := hN₀ (max N N₀) (le_max_right _ _)
    linarith

/-- If `Δ^k f ≡ C₁`, `Δ^k g ≡ C₂`, and `g(n) ≤ f(n)` for `n ≫ 0`,
then `C₂ ≤ C₁`. -/
lemma le_of_fwdDiff_const_of_eventually_le (k : ℕ) (f g : ℕ → ℝ) (C₁ C₂ : ℝ)
    (hf : ∀ n : ℕ, fwdDiff f k n = C₁) (hg : ∀ n : ℕ, fwdDiff g k n = C₂)
    (hev : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → g n ≤ f n) :
    C₂ ≤ C₁ := by
  have hdiff : ∀ n : ℕ, fwdDiff (fun m ↦ f m - g m) k n = C₁ - C₂ := fun n ↦ by
    rw [fwdDiff_sub, hf n, hg n]
  obtain ⟨N, hN⟩ := hev
  have hnonneg : 0 ≤ C₁ - C₂ :=
    nonneg_of_fwdDiff_const_of_eventually_nonneg k _ (C₁ - C₂) hdiff
      ⟨N, fun n hn ↦ sub_nonneg.mpr (hN n hn)⟩
  linarith

end FwdDiffAux

section SurjectiveLifting

private noncomputable abbrev cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens)
    (𝒢 : 𝒳.Modules) :
    CochainComplex (ModuleCat.{u} R) ℤ :=
  ((strictMonoCechComplexFunctor U).obj
    ((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢)).extend ComplexShape.embeddingUpNat

private lemma isStrictlyGE_cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens)
    (𝒢 : 𝒳.Modules) :
    (cechComplex R U 𝒢).IsStrictlyGE 0 := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  exact HomologicalComplex.isZero_extend_X
    ((strictMonoCechComplexFunctor U).obj ((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢))
    ComplexShape.embeddingUpNat i fun n hn ↦ by
      have : (n : ℤ) = i := hn.symm ▸ rfl
      omega

private lemma isStrictlyLE_cechComplex (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    {m : ℕ} (hm : Nat.card ι ≤ m) (𝒢 : 𝒳.Modules) :
    (cechComplex R U 𝒢).IsStrictlyLE (m : ℤ) := by
  rw [CochainComplex.isStrictlyLE_iff]
  intro i hi
  let C_sm := (strictMonoCechComplexFunctor U).obj
    ((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢)
  by_cases hex : ∃ n : ℕ, ComplexShape.embeddingUpNat.f n = i
  · obtain ⟨n, hn⟩ := hex
    have hn' : Nat.card ι ≤ n := by
      have : (n : ℤ) = i := hn.symm ▸ rfl
      omega
    have hz := isZero_strictMonoCechComplexFunctor_obj_X U hn'
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢)
    exact hz.of_iso (HomologicalComplex.extendXIso C_sm ComplexShape.embeddingUpNat hn)
  · exact HomologicalComplex.isZero_extend_X C_sm ComplexShape.embeddingUpNat i
      (by simpa using hex)

private lemma flat_strictMonoCechComplex_X {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] [Flat (𝒳 ↘ Spec (.of R))] {ι : Type u} [Finite ι]
    [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (ℒ : InvertibleSheaf 𝒳) (n : ℕ) :
    Module.Flat R
      (((strictMonoCechComplexFunctor U).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)).X n) := by
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  have hP (s : Finset ι) (hs : s.Nonempty) : Module.Flat R (P.obj (op (s.inf U))) :=
    Scheme.Modules.flat_sections_of_flat_stalk R ℒ.obj (hU s hs) fun x ↦
      FlatEuler.moduleFlat_stalk_of_invertibleSheaf (R := R) ℒ x.1
  have hfac (a : {a : Fin (n + 1) → ι // StrictMono a}) :
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    CompleteLattice.finite_product_of_forall_finset_inf
      (p := fun W ↦ Module.Flat R (P.obj (op W))) U hP a.1
  let e : ((strictMonoCechComplexFunctor U).obj P).X n ≅
      ∏ᶜ fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
        P.obj (op (∏ᶜ fun j ↦ U (a.1 j))) :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan U P n) (productIsProduct _)
  have _ : ∀ a : {a : Fin (n + 1) → ι // StrictMono a},
      Module.Flat R (P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) := hfac
  let _ : Fintype {a : Fin (n + 1) → ι // StrictMono a} := Fintype.ofFinite _
  have _ : Module.Flat R
      (∀ a : {a : Fin (n + 1) → ι // StrictMono a}, P.obj (op (∏ᶜ fun j ↦ U (a.1 j)))) :=
    Module.Flat.of_linearEquiv
      (DFinsupp.linearEquivFunOnFintype (R := R)
        (M := fun a : {a : Fin (n + 1) → ι // StrictMono a} ↦
          P.obj (op (∏ᶜ fun j ↦ U (a.1 j))))).symm
  exact Module.Flat.of_linearEquiv (e ≪≫ ModuleCat.piIsoPi _).toLinearEquiv

private noncomputable def mapExtendIso {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (e : c.Embedding c') :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e := by
  classical
  refine HomologicalComplex.Hom.isoOfComponents (fun i' ↦ ?_) (fun i' j' _ ↦ ?_)
  · by_cases hi : ∃ i, e.f i = i'
    · exact F.mapIso (K.extendXIso e hi.choose_spec) ≪≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi.choose_spec).symm
    · exact (F.map_isZero (K.isZero_extend_X e i' (by simpa using hi))).iso
        (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i' (by simpa using hi))
  · by_cases hi : ∃ i, e.f i = i'
    · by_cases hj : ∃ j, e.f j = j'
      · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
          hi, hj, ↓reduceDIte, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
        rw [K.extend_d_eq e hi.choose_spec hj.choose_spec,
          ((F.mapHomologicalComplex c).obj K).extend_d_eq e hi.choose_spec hj.choose_spec]
        simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
        simp only [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp,
          Functor.mapHomologicalComplex_obj_d]
      · simp only [Functor.mapHomologicalComplex_obj_X, Functor.mapHomologicalComplex_obj_d,
          hj, ↓reduceDIte]
        have hzj := ((F.mapHomologicalComplex c).obj K).isZero_extend_X e j' (by simpa using hj)
        exact hzj.eq_of_tgt _ _
    · simp only [Functor.mapHomologicalComplex_obj_X, hi, ↓reduceDIte]
      have hzi := F.map_isZero (K.isZero_extend_X e i' (by simpa using hi))
      exact hzi.eq_of_src _ _

private lemma mapExtendIso_hom_f {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] [HasZeroObject D] [Preadditive C] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex C c) (e : c.Embedding c') (hinj : Function.Injective e.f)
    {i : ι} {i' : ι'} (hi : e.f i = i') :
    (mapExtendIso F K e).hom.f i' =
      F.map (K.extendXIso e hi).hom ≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e hi).inv := by
  classical
  have hex : ∃ i₀, e.f i₀ = i' := ⟨i, hi⟩
  have hch : hex.choose = i := hinj (hex.choose_spec.trans hi.symm)
  dsimp only [mapExtendIso, HomologicalComplex.Hom.isoOfComponents]
  simp only [hex, ↓reduceDIte, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  subst hch
  rfl

private noncomputable def cohomologyCechComplexEquiv (R : Type u) [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] {ι : Type u} [Finite ι] [LinearOrder ι] (U : ι → 𝒳.Opens)
    (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U)) (hcover : ⨆ i, U i = ⊤)
    (𝒢 : 𝒳.Modules) [𝒢.IsQuasicoherent] (q : ℕ) :
    Scheme.Modules.Cohomology 𝒢 q ≃ₗ[R] (cechComplex R U 𝒢).homology (q : ℤ) :=
  let P := (Scheme.Modules.sectionsBasePresheafFunctor R).obj 𝒢
  let C_sm := (strictMonoCechComplexFunctor U).obj P
  let e1 := Scheme.Modules.homologyCechComplexLinearEquiv (S := CommRingCat.of R)
    U hU hcover 𝒢 q
  let e2 := ((strictMonoCechComplexHomotopyEquiv U P).toHomologyIso q).toLinearEquiv
  let e3 := (HomologicalComplex.extendHomologyIso C_sm ComplexShape.embeddingUpNat
    (rfl : ComplexShape.embeddingUpNat.f q = (q : ℤ))).symm.toLinearEquiv
  e1.symm ≪≫ₗ e2 ≪≫ₗ e3

private lemma kernel_extendScalars_surj_of_exact_free {R : Type u} [CommRing R] [IsDomain R]
    [ValuationRing R] {κ : Type u} [Field κ] (f : R →+* κ) (hf : Function.Surjective f)
    {P₀ P₁ P₂ : Type u} [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup P₂]
    [Module R P₀] [Module R P₁] [Module R P₂]
    [Module.Finite R P₀] [Module.Finite R P₁]
    [Module.Free R P₁] [Module.Free R P₂]
    (d₀ : P₀ →ₗ[R] P₁) (d₁ : P₁ →ₗ[R] P₂) (hex : Function.Exact d₀ d₁) :
    let _ : Algebra R κ := f.toAlgebra
    let d₀' : (κ ⊗[R] P₀) →ₗ[κ] (κ ⊗[R] P₁) := LinearMap.baseChange κ d₀
    ∀ x ∈ LinearMap.ker d₀', ∃ y ∈ LinearMap.ker d₀,
      (1 : κ) ⊗ₜ[R] y = x := by
  classical
  let _ : Algebra R κ := f.toAlgebra
  let B₁ : Submodule R P₁ := LinearMap.range d₀
  let B₂ : Submodule R P₂ := LinearMap.range d₁
  have _ : Module.Finite R B₁ := Module.Finite.range d₀
  have _ : Module.Finite R B₂ := Module.Finite.range d₁
  have _ : Module.Free R B₁ := ValuationRing.free_of_finite_of_isTorsionFree
  have _ : Module.Free R B₂ := ValuationRing.free_of_finite_of_isTorsionFree
  let b₁ := Module.Free.chooseBasis R B₁
  let b₂ := Module.Free.chooseBasis R B₂
  have hlift₁ : ∀ i, ∃ a : P₀, d₀ a = (b₁ i).1 := fun i ↦ (b₁ i).2
  have hlift₂ : ∀ j, ∃ c : P₁, d₁ c = (b₂ j).1 := fun j ↦ (b₂ j).2
  let s₀ : B₁ →ₗ[R] P₀ := b₁.constr R fun i ↦ Classical.choose (hlift₁ i)
  let s₂ : B₂ →ₗ[R] P₁ := b₂.constr R fun j ↦ Classical.choose (hlift₂ j)
  have hs₀ : ∀ z : B₁, d₀ (s₀ z) = z.1 := fun z ↦ by
    rw [← b₁.linearCombination_repr z]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, s₀,
      Module.Basis.constr_basis]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Submodule.coe_smul, Classical.choose_spec (hlift₁ i)]
  have hs₂ : ∀ w : B₂, d₁ (s₂ w) = w.1 := fun w ↦ by
    rw [← b₂.linearCombination_repr w]
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul, s₂,
      Module.Basis.constr_basis]
    rw [Submodule.coe_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Submodule.coe_smul, Classical.choose_spec (hlift₂ j)]
  let q₀ : P₀ →ₗ[R] B₁ :=
    { toFun := fun a ↦ ⟨d₀ a, a, rfl⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let q₁ : P₁ →ₗ[R] B₂ :=
    { toFun := fun c ↦ ⟨d₁ c, c, rfl⟩
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  let projK : P₀ →ₗ[R] LinearMap.ker d₀ :=
    { toFun := fun a ↦ ⟨a - s₀ (q₀ a), by
        rw [LinearMap.mem_ker, map_sub, hs₀ (q₀ a)]
        simp [q₀]⟩
      map_add' := fun a₁ a₂ ↦ by ext; simp [map_add]; abel
      map_smul' := fun r a ↦ by
        ext
        simp only [SetLike.val_smul, LinearMap.map_smul_of_tower]
        exact (smul_sub r a (s₀ (q₀ a))).symm }
  have hdecomp : ∀ a : P₀, a = (projK a).1 + s₀ (q₀ a) := fun a ↦
    (sub_add_cancel a (s₀ (q₀ a))).symm
  let projB₁ : P₁ →ₗ[R] B₁ :=
    { toFun := fun c ↦
        have hker : c - s₂ (q₁ c) ∈ LinearMap.ker d₁ := by
          rw [LinearMap.mem_ker, map_sub, hs₂ (q₁ c)]
          simp [q₁]
        ⟨c - s₂ (q₁ c), (hex _).mp hker⟩
      map_add' := fun c₁ c₂ ↦ by ext; simp [map_add]; abel
      map_smul' := fun r c ↦ by
        ext
        simp only [SetLike.val_smul, LinearMap.map_smul_of_tower]
        exact (smul_sub r c (s₂ (q₁ c))).symm }
  have hprojB₁_d₀ : ∀ a : P₀, projB₁ (d₀ a) = q₀ a := fun a ↦ by
    ext
    have hd1 : d₁ (d₀ a) = 0 := hex.apply_apply_eq_zero a
    have hq : q₁ (d₀ a) = 0 := Subtype.ext hd1
    change d₀ a - s₂ (q₁ (d₀ a)) = d₀ a
    rw [hq, map_zero, sub_zero]
  let φ : (κ ⊗[R] P₁) →ₗ[κ] (κ ⊗[R] B₁) := LinearMap.baseChange κ projB₁
  let ψ : (κ ⊗[R] P₀) →ₗ[κ] (κ ⊗[R] B₁) := LinearMap.baseChange κ q₀
  have hφd₀ : φ.comp (LinearMap.baseChange κ d₀) = ψ := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro c a
    simp only [LinearMap.coe_restrictScalars, φ, ψ, LinearMap.comp_apply,
      LinearMap.baseChange_tmul, hprojB₁_d₀]
  let ιK : LinearMap.ker d₀ →ₗ[R] P₀ := Submodule.subtype _
  let ιB₁ : B₁ →ₗ[R] P₀ := s₀
  have hid₀ : (LinearMap.baseChange κ ιK).comp (LinearMap.baseChange κ projK) +
      (LinearMap.baseChange κ ιB₁).comp ψ = LinearMap.id := by
    apply LinearMap.restrictScalars_injective R
    apply TensorProduct.ext'
    intro c a
    simp only [LinearMap.coe_restrictScalars, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply, LinearMap.baseChange_tmul, ψ, ιK, ιB₁, ← TensorProduct.tmul_add]
    congr 1
    exact (hdecomp a).symm
  intro _ _ x hx
  have hψx : ψ x = 0 := by
    have h1 := LinearMap.congr_fun hφd₀ x
    rw [LinearMap.comp_apply, LinearMap.mem_ker.mp hx, map_zero] at h1
    exact h1.symm
  have hx_eq : LinearMap.baseChange κ ιK (LinearMap.baseChange κ projK x) = x := by
    have h1 := LinearMap.congr_fun hid₀ x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, hψx, map_zero,
      add_zero] at h1
    exact h1
  let u := LinearMap.baseChange κ projK x
  have hsurj_ker : ∀ z : κ ⊗[R] LinearMap.ker d₀, ∃ y : LinearMap.ker d₀,
      (1 : κ) ⊗ₜ[R] y = z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul c y =>
      obtain ⟨r, rfl⟩ := hf c
      refine ⟨r • y, ?_⟩
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      rfl
    | add z₁ z₂ ih₁ ih₂ =>
      obtain ⟨y₁, hy₁⟩ := ih₁
      obtain ⟨y₂, hy₂⟩ := ih₂
      exact ⟨y₁ + y₂, by rw [TensorProduct.tmul_add, hy₁, hy₂]⟩
  obtain ⟨y, hy⟩ := hsurj_ker u
  refine ⟨y.1, y.2, ?_⟩
  change LinearMap.baseChange κ ιK ((1 : κ) ⊗ₜ[R] y) = x
  rw [hy]
  exact hx_eq

private noncomputable def kerToHomology {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    LinearMap.ker (C.d 0 1).hom →ₗ[R] C.homology 0 :=
  ((C.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv.hom).comp
    (((C.sc' (-1) 0 1).homologyπ.hom).comp
      (((C.sc' (-1) 0 1).moduleCatCyclesIso.inv).hom))

private lemma kerToHomology_surjective {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) :
    Function.Surjective (kerToHomology C) := by
  let S := C.sc' (-1) 0 1
  have h1 : Function.Surjective (S.moduleCatCyclesIso.inv).hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have h2 : Function.Surjective S.homologyπ.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  have h3 : Function.Surjective (C.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv.hom :=
    (ModuleCat.epi_iff_surjective _).mp inferInstance
  exact h3.comp (h2.comp h1)

private lemma kerToHomology_injective {R : Type u} [CommRing R]
    (C : CochainComplex (ModuleCat.{u} R) ℤ) [C.IsStrictlyGE 0] :
    Function.Injective (kerToHomology C) := by
  let S := C.sc' (-1) 0 1
  have hz : IsZero (C.X (-1)) := C.isZero_of_isStrictlyGE 0 (-1) (by omega)
  have hsub : Subsingleton S.X₁ := ModuleCat.subsingleton_of_isZero hz
  have hbot : LinearMap.range S.moduleCatToCycles = ⊥ := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_bot]
    constructor
    · rintro ⟨a, ha⟩
      rw [Subsingleton.elim a 0, map_zero] at ha
      exact ha.symm
    · rintro rfl
      exact ⟨0, map_zero _⟩
  have hmkq : Function.Injective (LinearMap.range S.moduleCatToCycles).mkQ := by
    intro a b hab
    simpa using congrArg (S.moduleCatToCycles.range.quotEquivOfEqBot hbot) hab
  have hπ : Function.Injective
      (S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ S.moduleCatHomologyIso.hom).hom := by
    rw [S.moduleCatCyclesIso_inv_π_assoc, Iso.inv_hom_id, Category.comp_id]
    exact hmkq
  intro x₁ x₂ hx
  apply hπ
  have hiso : Function.Injective (C.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv.hom :=
    (ModuleCat.mono_iff_injective _).mp inferInstance
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp]
  exact congrArg S.moduleCatHomologyIso.hom.hom (hiso hx)

private lemma kerToHomology_naturality {R : Type u} [CommRing R]
    {C D : CochainComplex (ModuleCat.{u} R) ℤ} (φ : C ⟶ D)
    (c : LinearMap.ker (C.d 0 1).hom) :
    HomologicalComplex.homologyMap φ 0 (kerToHomology C c) =
      kerToHomology D ⟨φ.f 0 c.1, by
        have hcd := congrArg (fun f ↦ f c.1) (ModuleCat.hom_ext_iff.mp (φ.comm 0 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcd ⊢
        rw [LinearMap.mem_ker, hcd, LinearMap.mem_ker.mp c.2, map_zero]⟩ := by
  let SC := C.sc' (-1) 0 1
  let SD := D.sc' (-1) 0 1
  let φsc : SC ⟶ SD :=
    { τ₁ := φ.f (-1)
      τ₂ := φ.f 0
      τ₃ := φ.f 1
      comm₁₂ := φ.comm (-1) 0
      comm₂₃ := φ.comm 0 1 }
  have hnat_hom :
      HomologicalComplex.homologyMap φ 0 ≫
        (D.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom =
      (C.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).hom ≫
        ShortComplex.homologyMap φsc := by
    rw [← cancel_epi (C.homologyπ 0)]
    simp only [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.π_homologyIsoSc'_hom,
      HomologicalComplex.π_homologyIsoSc'_hom_assoc]
    rw [← Category.assoc, ShortComplex.homologyπ_naturality φsc, ← Category.assoc]
    congr 1
    rw [← cancel_mono (SD.iCycles)]
    simp [SC, SD, φsc]
  have hnat_inv :
      (C.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv ≫
        HomologicalComplex.homologyMap φ 0 =
      ShortComplex.homologyMap φsc ≫
        (D.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact hnat_hom
  have hcyc :
      (SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
        SD.moduleCatCyclesIso.hom).hom c =
      ⟨φ.f 0 c.1, by
        have hcd := congrArg (fun f ↦ f c.1) (ModuleCat.hom_ext_iff.mp (φ.comm 0 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcd ⊢
        change (D.d 0 1).hom ((φ.f 0).hom c.1) = 0
        rw [hcd, LinearMap.mem_ker.mp c.2, map_zero]⟩ := by
    apply Subtype.ext
    have hcomp :
        (SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
          SD.moduleCatCyclesIso.hom) ≫ SD.moduleCatLeftHomologyData.i =
        SC.moduleCatLeftHomologyData.i ≫ φ.f 0 := by
      rw [Category.assoc, Category.assoc, SD.moduleCatCyclesIso_hom_i,
        ShortComplex.cyclesMap_i, ← Category.assoc, SC.moduleCatCyclesIso_inv_iCycles]
    exact congrArg (fun f ↦ f c) (ModuleCat.hom_ext_iff.mp hcomp)
  have hstep1 :
      HomologicalComplex.homologyMap φ 0 (kerToHomology C c) =
        (D.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv
          (SD.homologyπ ((ShortComplex.cyclesMap φsc) (SC.moduleCatCyclesIso.inv c))) := by
    have h1 := ConcreteCategory.congr_hom hnat_inv (SC.homologyπ (SC.moduleCatCyclesIso.inv c))
    have h2 := ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φsc)
      (SC.moduleCatCyclesIso.inv c)
    change HomologicalComplex.homologyMap φ 0
        ((C.homologyIsoSc' (-1) 0 1 (by simp) (by simp)).inv
          (SC.homologyπ (SC.moduleCatCyclesIso.inv c))) = _
    rw [← ConcreteCategory.comp_apply _ (HomologicalComplex.homologyMap φ 0), h1]
    simp only [ConcreteCategory.comp_apply,
      ← ConcreteCategory.comp_apply _ (ShortComplex.homologyMap φsc), h2]
  have heq : (ShortComplex.cyclesMap φsc) (SC.moduleCatCyclesIso.inv c) =
      SD.moduleCatCyclesIso.inv ⟨φ.f 0 c.1, by
        have hcd := congrArg (fun f ↦ f c.1) (ModuleCat.hom_ext_iff.mp (φ.comm 0 1))
        simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcd ⊢
        change (D.d 0 1).hom ((φ.f 0).hom c.1) = 0
        rw [hcd, LinearMap.mem_ker.mp c.2, map_zero]⟩ := by
    have hinv := congrArg (ConcreteCategory.hom SD.moduleCatCyclesIso.inv) hcyc
    have hcomp1 :
        SD.moduleCatCyclesIso.inv
            ((SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
              SD.moduleCatCyclesIso.hom) c) =
          (ShortComplex.cyclesMap φsc) (SC.moduleCatCyclesIso.inv c) := by
      have hcat :
          (SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc ≫
            SD.moduleCatCyclesIso.hom) ≫ SD.moduleCatCyclesIso.inv =
            SC.moduleCatCyclesIso.inv ≫ ShortComplex.cyclesMap φsc := by
        rw [Category.assoc, Category.assoc, SD.moduleCatCyclesIso.hom_inv_id, Category.comp_id]
      exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcat) c
    exact hcomp1.symm.trans hinv
  rw [hstep1, heq]
  rfl

private lemma strictMonoCechComplexπ_congr0 {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens)
    (Psh : 𝒳.Opensᵒᵖ ⥤ ModuleCat.{u} R)
    (w : ((strictMonoCechComplexFunctor U).obj Psh).X 0)
    (a a' : {a : Fin 1 → ι // StrictMono a}) (ha : a = a') (W : 𝒳.Opens)
    (f : W ⟶ (∏ᶜ fun k ↦ U (a.1 k))) (g : W ⟶ (∏ᶜ fun k ↦ U (a'.1 k))) :
    Psh.map f.op (strictMonoCechComplexπ U Psh a w) =
      Psh.map g.op (strictMonoCechComplexπ U Psh a' w) := by
  subst ha
  exact congrArg (fun h ↦ Psh.map h.op (strictMonoCechComplexπ U Psh a w))
    (Subsingleton.elim f g)

private lemma strictMonoCechComplexπ_fin1_sort {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    {ι : Type u} [LinearOrder ι] (U : ι → 𝒳.Opens)
    (Psh : 𝒳.Opensᵒᵖ ⥤ ModuleCat.{u} R) (a0 : {a : Fin 1 → ι // StrictMono a})
    (ha0_inj : Function.Injective a0.1) :
    strictMonoCechComplexπ U Psh
        ⟨a0.1 ∘ Tuple.sort a0.1, Tuple.strictMono_comp_sort ha0_inj⟩ ≫
      Psh.map (Pi.lift fun j ↦ Pi.π (fun k ↦ U (a0.1 k)) (Tuple.sort a0.1 j)).op =
      strictMonoCechComplexπ U Psh a0 := by
  have hsort : (⟨a0.1 ∘ Tuple.sort a0.1, Tuple.strictMono_comp_sort ha0_inj⟩ :
      {a : Fin 1 → ι // StrictMono a}) = a0 := by
    ext x
    have hx0 : Tuple.sort a0.1 x = x := Subsingleton.elim _ _
    simp [hx0]
  ext w
  have h1 := strictMonoCechComplexπ_congr0 U Psh w _ a0 hsort (∏ᶜ fun j ↦ U (a0.1 j))
    (Pi.lift fun j ↦ Pi.π (fun k ↦ U (a0.1 k)) (Tuple.sort a0.1 j))
    (𝟙 (∏ᶜ fun j ↦ U (a0.1 j)))
  simpa [ModuleCat.hom_comp, LinearMap.comp_apply] using h1

private noncomputable def specialFiberCechRes {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] (ℒ : InvertibleSheaf 𝒳)
    {ι : Type u} [LinearOrder ι] (Us : ι → (specialFiber R 𝒳).Opens)
    (t : Γ((Scheme.Modules.pullback (specialFiberFst R 𝒳)).obj ℒ.obj,
      (specialFiberFst R 𝒳) ⁻¹ᵁ ⊤)) :
    (((strictMonoCechComplexFunctor Us).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor (IsLocalRing.ResidueField R)).obj
        ((Scheme.Modules.pullback (specialFiberFst R 𝒳)).obj ℒ.obj))).extend
      ComplexShape.embeddingUpNat).X 0 :=
  let κ := IsLocalRing.ResidueField R
  let fst := specialFiberFst R 𝒳
  let Psh_s :=
    (Scheme.Modules.sectionsBasePresheafFunctor κ).obj ((Scheme.Modules.pullback fst).obj ℒ.obj)
  let C_sm_s := (strictMonoCechComplexFunctor Us).obj Psh_s
  let eNat := ComplexShape.embeddingUpNat
  let eX_s0 : (C_sm_s.extend eNat).X 0 ≅ C_sm_s.X 0 :=
    HomologicalComplex.extendXIso C_sm_s eNat rfl
  let Z0 : {a : Fin 1 → ι // StrictMono a} → ModuleCat.{u} κ := fun a ↦
    Psh_s.obj (op (∏ᶜ fun j ↦ Us (a.1 j)))
  let eFan_s0 : C_sm_s.X 0 ≅ ∏ᶜ Z0 :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan Us Psh_s 0)
      (productIsProduct Z0)
  let leTopS : ∀ W : (specialFiber R 𝒳).Opens, W ⟶ fst ⁻¹ᵁ ⊤ := fun _ ↦
    homOfLE (le_top.trans_eq fst.preimage_top.symm)
  let f_res : ∀ a : {a : Fin 1 → ι // StrictMono a}, Z0 a := fun a ↦
    Psh_s.map (leTopS (∏ᶜ fun j ↦ Us (a.1 j))).op t
  eX_s0.inv (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res))

private lemma specialFiberCechRes_mem_ker {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] (ℒ : InvertibleSheaf 𝒳)
    {ι : Type u} [LinearOrder ι] (Us : ι → (specialFiber R 𝒳).Opens)
    (t : Γ((Scheme.Modules.pullback (specialFiberFst R 𝒳)).obj ℒ.obj,
      (specialFiberFst R 𝒳) ⁻¹ᵁ ⊤)) :
    specialFiberCechRes ℒ Us t ∈ LinearMap.ker
      ((((strictMonoCechComplexFunctor Us).obj
        ((Scheme.Modules.sectionsBasePresheafFunctor (IsLocalRing.ResidueField R)).obj
          ((Scheme.Modules.pullback (specialFiberFst R 𝒳)).obj ℒ.obj))).extend
        ComplexShape.embeddingUpNat).d 0 1).hom := by
  let κ := IsLocalRing.ResidueField R
  let fst := specialFiberFst R 𝒳
  let Psh_s :=
    (Scheme.Modules.sectionsBasePresheafFunctor κ).obj ((Scheme.Modules.pullback fst).obj ℒ.obj)
  let C_sm_s := (strictMonoCechComplexFunctor Us).obj Psh_s
  let eNat := ComplexShape.embeddingUpNat
  let eX_s0 : (C_sm_s.extend eNat).X 0 ≅ C_sm_s.X 0 :=
    HomologicalComplex.extendXIso C_sm_s eNat rfl
  let Z0 : {a : Fin 1 → ι // StrictMono a} → ModuleCat.{u} κ := fun a ↦
    Psh_s.obj (op (∏ᶜ fun j ↦ Us (a.1 j)))
  let eFan_s0 : C_sm_s.X 0 ≅ ∏ᶜ Z0 :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan Us Psh_s 0)
      (productIsProduct Z0)
  let leTopS : ∀ W : (specialFiber R 𝒳).Opens, W ⟶ fst ⁻¹ᵁ ⊤ := fun _ ↦
    homOfLE (le_top.trans_eq fst.preimage_top.symm)
  let f_res : ∀ a : {a : Fin 1 → ι // StrictMono a}, Z0 a := fun a ↦
    Psh_s.map (leTopS (∏ᶜ fun j ↦ Us (a.1 j))).op t
  rw [LinearMap.mem_ker]
  let eX_s1 : (C_sm_s.extend eNat).X 1 ≅ C_sm_s.X 1 :=
    HomologicalComplex.extendXIso C_sm_s eNat (rfl : eNat.f 1 = 1)
  have hcomp_iso : (C_sm_s.extend eNat).d 0 1 = eX_s0.hom ≫ C_sm_s.d 0 1 ≫ eX_s1.inv :=
    HomologicalComplex.extend_d_eq C_sm_s eNat rfl rfl
  rw [hcomp_iso]
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change eX_s1.inv (C_sm_s.d 0 1
      (eX_s0.hom (eX_s0.inv (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res))))) = 0
  rw [← ConcreteCategory.comp_apply eX_s0.inv eX_s0.hom, Iso.inv_hom_id,
    ConcreteCategory.id_apply]
  let Z1 : {a : Fin 2 → ι // StrictMono a} → ModuleCat.{u} κ := fun a ↦
    Psh_s.obj (op (∏ᶜ fun j ↦ Us (a.1 j)))
  let eFan_s1 : C_sm_s.X 1 ≅ ∏ᶜ Z1 :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan Us Psh_s 1)
      (productIsProduct Z1)
  suffices h_d0 : C_sm_s.d 0 1 (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res)) = 0 by
    rw [h_d0, map_zero]
  suffices h_pi : (eFan_s1.hom ≫ (ModuleCat.piIsoPi Z1).hom)
      (C_sm_s.d 0 1 (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res))) = 0 by
    exact (ModuleCat.mono_iff_injective (eFan_s1.hom ≫ (ModuleCat.piIsoPi Z1).hom)).mp
      inferInstance (h_pi.trans (map_zero _).symm)
  ext b
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
  change ((ModuleCat.piIsoPi Z1).hom
    (eFan_s1.hom (C_sm_s.d 0 1 (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res))))) b = 0
  have hproj1 := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.mp (ModuleCat.piIsoPi_hom_ker_subtype Z1 b))
    (eFan_s1.hom (C_sm_s.d 0 1 (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res))))
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
    LinearMap.proj_apply] at hproj1
  rw [hproj1]
  have hπ := strictMonoCechComplexFunctor_obj_d_comp_π Us Psh_s 0 b
  have hfan_comm1 : eFan_s1.hom ≫ Pi.π Z1 b = strictMonoCechComplexπ Us Psh_s b :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
  have hfan_comm0 : ∀ a : {a : Fin 1 → ι // StrictMono a},
      eFan_s0.inv ≫ strictMonoCechComplexπ Us Psh_s a = Pi.π Z0 a := fun a ↦ by
    have h0 : eFan_s0.hom ≫ Pi.π Z0 a = strictMonoCechComplexπ Us Psh_s a :=
      IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
    rw [← h0, Iso.inv_hom_id_assoc]
  rw [← ConcreteCategory.comp_apply eFan_s1.hom (Pi.π Z1 b), hfan_comm1,
    ← ConcreteCategory.comp_apply (C_sm_s.d 0 1) (strictMonoCechComplexπ Us Psh_s b), hπ]
  simp only [ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply,
    ModuleCat.hom_comp, LinearMap.comp_apply]
  have hterm : ∀ m : Fin 2,
      (Psh_s.map (Pi.lift fun x ↦ Pi.π (fun j ↦ Us (b.1 j)) (m.succAbove x)).op)
        (strictMonoCechComplexπ Us Psh_s
          ⟨b.1 ∘ m.succAbove, b.2.comp (Fin.strictMono_succAbove m)⟩
          (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res))) =
      Psh_s.map (leTopS (∏ᶜ fun j ↦ Us (b.1 j))).op
        (t : Psh_s.obj (op (fst ⁻¹ᵁ ⊤))) := by
    intro m
    let a₀ : {a : Fin 1 → ι // StrictMono a} :=
      ⟨b.1 ∘ m.succAbove, b.2.comp (Fin.strictMono_succAbove m)⟩
    change (Psh_s.map _) ((eFan_s0.inv ≫ strictMonoCechComplexπ Us Psh_s a₀) _) = _
    rw [hfan_comm0 a₀]
    have hpi : (Pi.π Z0 a₀) ((ModuleCat.piIsoPi Z0).inv f_res) = f_res a₀ := by
      have hproj0 := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (ModuleCat.piIsoPi_hom_ker_subtype Z0 a₀))
        ((ModuleCat.piIsoPi Z0).inv f_res)
      have hid := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (ModuleCat.piIsoPi Z0).inv_hom_id) f_res
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom,
        LinearMap.proj_apply, ModuleCat.hom_id, LinearMap.id_apply] at hproj0 hid
      exact hproj0.symm.trans (congrFun hid a₀)
    rw [hpi]
    dsimp only [f_res]
    have hcomp_s : Psh_s.map (leTopS (∏ᶜ fun j ↦ Us (a₀.1 j))).op ≫
        Psh_s.map (Pi.lift fun x ↦ Pi.π (fun j ↦ Us (b.1 j)) (m.succAbove x)).op =
        Psh_s.map (leTopS (∏ᶜ fun j ↦ Us (b.1 j))).op := by
      rw [← Functor.map_comp, ← op_comp]
      congr 1
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp_s) t
  simp_rw [hterm]
  simp [Fin.sum_univ_two]

private lemma strictMonoCechComplex_glue_of_cycle {R : Type u} [CommRing R] {𝒳 : Scheme.{u}}
    [𝒳.Over (Spec (.of R))] (ℒ : InvertibleSheaf 𝒳) {ι : Type u} [LinearOrder ι]
    (U : ι → 𝒳.Opens) (hcover : ⨆ i, U i = ⊤)
    (w : ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)).X 0)
    (hdw : ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)).d 0 1 w = 0) :
    ∃ s : Γ(ℒ.obj, ⊤), ∀ i : ι,
      ℒ.obj.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s =
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj).map
        (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : U i ≤ U i))).op
        (strictMonoCechComplexπ U
          ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)
          ⟨fun _ ↦ i, fun a b hab ↦ absurd hab
            (by rw [(Fin.ext (by omega) : a = b)]; exact lt_irrefl _)⟩
          w) := by
  let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  let mk0 : ι → {a : Fin 1 → ι // StrictMono a} := fun i ↦
    ⟨fun _ ↦ i, fun a b hab ↦ absurd hab
      (by rw [(Fin.ext (by omega) : a = b)]; exact lt_irrefl _)⟩
  let s_loc : ∀ i : ι, Γ(ℒ.obj, U i) := fun i ↦
    Psh.map (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : U i ≤ U i))).op
      (strictMonoCechComplexπ U Psh (mk0 i) w)
  have hs_compat : ∀ i j : ι,
      Psh.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s_loc i) =
      Psh.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s_loc j) := by
    have hlt_compat : ∀ {i j : ι} (hij : i < j),
        Psh.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s_loc i) =
        Psh.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s_loc j) := by
      intro i j hij
      let b : {a : Fin 2 → ι // StrictMono a} :=
        ⟨![i, j], Fin.strictMono_iff_lt_succ.mpr fun k ↦ by
          fin_cases k
          exact hij⟩
      have hπb := congrArg (fun f ↦ f w)
        (ModuleCat.hom_ext_iff.mp (strictMonoCechComplexFunctor_obj_d_comp_π U Psh 0 b))
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply,
        ModuleCat.hom_sum, ModuleCat.hom_zsmul, LinearMap.sum_apply, LinearMap.smul_apply] at hπb
      rw [hdw, map_zero, Fin.sum_univ_two] at hπb
      simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_zsmul,
        Nat.one_mod, pow_one, neg_one_zsmul] at hπb
      have hsub0 : (⟨b.1 ∘ (0 : Fin 2).succAbove,
          b.2.comp (Fin.strictMono_succAbove 0)⟩ :
          {a : Fin 1 → ι // StrictMono a}) = mk0 j := by
        ext x; fin_cases x; rfl
      have hsub1 : (⟨b.1 ∘ (1 : Fin 2).succAbove,
          b.2.comp (Fin.strictMono_succAbove 1)⟩ :
          {a : Fin 1 → ι // StrictMono a}) = mk0 i := by
        ext x; fin_cases x; rfl
      let le_prod : (U i ⊓ U j) ⟶ (∏ᶜ fun k : Fin 2 ↦ U (b.1 k)) :=
        Pi.lift fun k : Fin 2 ↦ match k with
          | 0 => homOfLE inf_le_left
          | 1 => homOfLE inf_le_right
      have hres := congrArg (Psh.map le_prod.op) hπb.symm
      rw [map_add, map_neg, map_zero, ← Functor.map_comp_apply,
        ← Functor.map_comp_apply, ← op_comp, ← op_comp] at hres
      have hl1 : Psh.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s_loc i) =
          Psh.map (le_prod ≫ Pi.lift fun x ↦ Pi.π (fun k ↦ U (b.1 k))
            ((1 : Fin 2).succAbove x)).op
            (strictMonoCechComplexπ U Psh ⟨b.1 ∘ (1 : Fin 2).succAbove,
              b.2.comp (Fin.strictMono_succAbove 1)⟩ w) := by
        dsimp only [s_loc]
        rw [← Functor.map_comp_apply, ← op_comp]
        exact strictMonoCechComplexπ_congr0 U Psh w (mk0 i) _ hsub1.symm (U i ⊓ U j) _ _
      have hl2 : Psh.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s_loc j) =
          Psh.map (le_prod ≫ Pi.lift fun x ↦ Pi.π (fun k ↦ U (b.1 k))
            ((0 : Fin 2).succAbove x)).op
            (strictMonoCechComplexπ U Psh ⟨b.1 ∘ (0 : Fin 2).succAbove,
              b.2.comp (Fin.strictMono_succAbove 0)⟩ w) := by
        dsimp only [s_loc]
        rw [← Functor.map_comp_apply, ← op_comp]
        exact strictMonoCechComplexπ_congr0 U Psh w (mk0 j) _ hsub0.symm (U i ⊓ U j) _ _
      rw [← hl2, ← hl1] at hres
      exact (add_neg_eq_zero.mp hres).symm
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hlt_compat hij
    · rfl
    · have h1 := (hlt_compat hij).symm
      let eqv : U i ⊓ U j ⟶ U j ⊓ U i := homOfLE (le_of_eq (inf_comm (U i) (U j)))
      have hL : Psh.map eqv.op (Psh.map (homOfLE (inf_le_right : U j ⊓ U i ≤ U i)).op
            (s_loc i : Psh.obj (op (U i)))) =
          Psh.map (homOfLE (inf_le_left : U i ⊓ U j ≤ U i)).op (s_loc i) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun h : U i ⊓ U j ⟶ U i ↦ Psh.map h.op (s_loc i))
          (Subsingleton.elim _ _)
      have hR : Psh.map eqv.op (Psh.map (homOfLE (inf_le_left : U j ⊓ U i ≤ U j)).op
            (s_loc j : Psh.obj (op (U j)))) =
          Psh.map (homOfLE (inf_le_right : U i ⊓ U j ≤ U j)).op (s_loc j) := by
        rw [← Functor.map_comp_apply, ← op_comp]
        exact congrArg (fun h : U i ⊓ U j ⟶ U j ↦ Psh.map h.op (s_loc j))
          (Subsingleton.elim _ _)
      exact hL.symm.trans ((congrArg (Psh.map eqv.op) h1).trans hR)
  have hs_compat' : TopCat.Presheaf.IsCompatible ℒ.obj.presheaf U s_loc := by
    intro i j
    have hL : Opens.infLELeft (U i) (U j) = homOfLE (inf_le_left : U i ⊓ U j ≤ U i) :=
      Subsingleton.elim _ _
    have hR : Opens.infLERight (U i) (U j) = homOfLE (inf_le_right : U i ⊓ U j ≤ U j) :=
      Subsingleton.elim _ _
    rw [hL, hR]
    exact hs_compat i j
  obtain ⟨s, hs_loc, -⟩ :=
    TopCat.Sheaf.existsUnique_gluing' ⟨ℒ.obj.presheaf, ℒ.obj.isSheaf⟩
      U ⊤ (fun _ ↦ homOfLE le_top) hcover.ge s_loc hs_compat'
  refine ⟨s, fun i ↦ ?_⟩
  simpa only [s_loc, mk0] using hs_loc i

private lemma specialFiber_section_eq_of_cech_lift {R : Type u} [CommRing R] [IsLocalRing R]
    {𝒳 : Scheme.{u}} [𝒳.Over (Spec (.of R))] (ℒ : InvertibleSheaf 𝒳)
    {ι : Type u} [Finite ι] [LinearOrder ι]
    (U : ι → 𝒳.Opens) (hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U))
    (hcover : ⨆ i, U i = ⊤)
    (t : Γ((Scheme.Modules.pullback (specialFiberFst R 𝒳)).obj ℒ.obj,
      (specialFiberFst R 𝒳) ⁻¹ᵁ ⊤))
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (ψ : P ⟶ ((strictMonoCechComplexFunctor U).obj
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)).extend
      ComplexShape.embeddingUpNat)
    (y : P.X 0)
    (s : Γ(ℒ.obj, ⊤))
    (hs_loc : ∀ i : ι,
      ℒ.obj.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s =
      ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj).map
        (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : U i ≤ U i))).op
        (strictMonoCechComplexπ U
          ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj)
          ⟨fun _ ↦ i, fun a b hab ↦ absurd hab
            (by rw [(Fin.ext (by omega) : a = b)]; exact lt_irrefl _)⟩
          ((HomologicalComplex.extendXIso ((strictMonoCechComplexFunctor U).obj
            ((Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj))
            ComplexShape.embeddingUpNat (rfl : ComplexShape.embeddingUpNat.f 0 = 0)).hom
            (ψ.f 0 y))))
    (hΦ_eq :
      let κ := IsLocalRing.ResidueField R
      let fst := specialFiberFst R 𝒳
      let Hpb : IsPullback fst (specialFiber R 𝒳 ↘ Spec (.of κ)) (𝒳 ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := IsPullback.of_hasPullback _ _
      let _ : Algebra R κ := (IsLocalRing.residue R).toAlgebra
      let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R κ)
      let F_C := F.mapHomologicalComplex (.up ℤ)
      let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
      let C_sm := (strictMonoCechComplexFunctor U).obj Psh
      let Us := fun i ↦ fst ⁻¹ᵁ U i
      let Psh_s :=
        (Scheme.Modules.sectionsBasePresheafFunctor κ).obj
          ((Scheme.Modules.pullback fst).obj ℒ.obj)
      let C_sm_s := (strictMonoCechComplexFunctor Us).obj Psh_s
      let eNat := ComplexShape.embeddingUpNat
      let φ1 : F_C.obj P ⟶ F_C.obj (C_sm.extend eNat) := F_C.map ψ
      let e2 : F_C.obj (C_sm.extend eNat) ≅
          ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend eNat :=
        mapExtendIso F C_sm eNat
      let Φ_nat :=
        (F.mapHomologicalComplex (.up ℕ)).map ((fromStrictMonoCechComplex U).app Psh) ≫
        (cechComplexBaseChangeIso Hpb U ℒ.obj hU).hom ≫
        (toStrictMonoCechComplex Us).app Psh_s
      let Φ : F_C.obj P ⟶ C_sm_s.extend eNat :=
        φ1 ≫ e2.hom ≫ HomologicalComplex.extendMap Φ_nat eNat
      Φ.f 0 ((1 : κ) ⊗ₜ[R] y) = specialFiberCechRes ℒ Us t) :
    (specialFiberFst R 𝒳).pullbackSections ℒ.obj ⊤ s = t := by
  let κ := IsLocalRing.ResidueField R
  let fst := specialFiberFst R 𝒳
  let Hpb : IsPullback fst (specialFiber R 𝒳 ↘ Spec (.of κ)) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) := IsPullback.of_hasPullback _ _
  let _ : Algebra R κ := (IsLocalRing.residue R).toAlgebra
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R κ)
  let F_C := F.mapHomologicalComplex (.up ℤ)
  let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  let C_sm := (strictMonoCechComplexFunctor U).obj Psh
  let Us : ι → (specialFiber R 𝒳).Opens := fun i ↦ fst ⁻¹ᵁ U i
  let Psh_s :=
    (Scheme.Modules.sectionsBasePresheafFunctor κ).obj ((Scheme.Modules.pullback fst).obj ℒ.obj)
  let C_sm_s := (strictMonoCechComplexFunctor Us).obj Psh_s
  let eNat := ComplexShape.embeddingUpNat
  let φ1 : F_C.obj P ⟶ F_C.obj (C_sm.extend eNat) := F_C.map ψ
  let e2 : F_C.obj (C_sm.extend eNat) ≅
      ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend eNat :=
    mapExtendIso F C_sm eNat
  let Φ_nat :=
    (F.mapHomologicalComplex (.up ℕ)).map ((fromStrictMonoCechComplex U).app Psh) ≫
    (cechComplexBaseChangeIso Hpb U ℒ.obj hU).hom ≫
    (toStrictMonoCechComplex Us).app Psh_s
  let Φ : F_C.obj P ⟶ C_sm_s.extend eNat :=
    φ1 ≫ e2.hom ≫ HomologicalComplex.extendMap Φ_nat eNat
  let eX_0 : (C_sm.extend eNat).X 0 ≅ C_sm.X 0 := HomologicalComplex.extendXIso C_sm eNat rfl
  let eX_s0 : (C_sm_s.extend eNat).X 0 ≅ C_sm_s.X 0 :=
    HomologicalComplex.extendXIso C_sm_s eNat rfl
  let Z0 : {a : Fin 1 → ι // StrictMono a} → ModuleCat.{u} κ := fun a ↦
    Psh_s.obj (op (∏ᶜ fun j ↦ Us (a.1 j)))
  let eFan_s0 : C_sm_s.X 0 ≅ ∏ᶜ Z0 :=
    IsLimit.conePointUniqueUpToIso (isLimitStrictMonoCechComplexFan Us Psh_s 0)
      (productIsProduct Z0)
  let leTopS : ∀ W : (specialFiber R 𝒳).Opens, W ⟶ fst ⁻¹ᵁ ⊤ := fun _ ↦
    homOfLE (le_top.trans_eq fst.preimage_top.symm)
  let f_res : ∀ a : {a : Fin 1 → ι // StrictMono a}, Z0 a := fun a ↦
    Psh_s.map (leTopS (∏ᶜ fun j ↦ Us (a.1 j))).op t
  let mk0 : ι → {a : Fin 1 → ι // StrictMono a} := fun i ↦
    ⟨fun _ ↦ i, fun a b hab ↦ (lt_irrefl _ ((Subsingleton.elim a b).symm ▸ hab)).elim⟩
  have hcover_s : ⊤ ≤ ⨆ i, Us i := by
    intro x _
    have hx : fst x ∈ (⊤ : 𝒳.Opens) := trivial
    rw [← hcover, Opens.mem_iSup] at hx
    obtain ⟨i, hi⟩ := hx
    exact Opens.mem_iSup.mpr ⟨i, hi⟩
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨((Scheme.Modules.pullback fst).obj ℒ.obj).presheaf,
    ((Scheme.Modules.pullback fst).obj ℒ.obj).isSheaf⟩ Us (fst ⁻¹ᵁ ⊤)
    (fun i ↦ leTopS (Us i)) hcover_s
  intro i
  have hcomp_eq : ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom (eX_s0.hom
      (Φ.f 0 ((1 : κ) ⊗ₜ[R] y))))) (mk0 i) =
      ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom (eX_s0.hom (specialFiberCechRes ℒ Us t))))
        (mk0 i) := by
    rw [hΦ_eq]
  have hrhs : ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom (eX_s0.hom
      (specialFiberCechRes ℒ Us t)))) (mk0 i) =
      Psh_s.map (leTopS (∏ᶜ fun j ↦ Us ((mk0 i).1 j))).op t := by
    change ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom (eX_s0.hom
        (eX_s0.inv (eFan_s0.inv ((ModuleCat.piIsoPi Z0).inv f_res)))))) (mk0 i) = _
    rw [← ConcreteCategory.comp_apply eX_s0.inv eX_s0.hom, Iso.inv_hom_id,
      ConcreteCategory.id_apply, ← ConcreteCategory.comp_apply eFan_s0.inv eFan_s0.hom,
      Iso.inv_hom_id, ConcreteCategory.id_apply,
      ← ConcreteCategory.comp_apply (ModuleCat.piIsoPi Z0).inv (ModuleCat.piIsoPi Z0).hom,
      Iso.inv_hom_id, ConcreteCategory.id_apply]
  have hlhs : ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom (eX_s0.hom
      (Φ.f 0 ((1 : κ) ⊗ₜ[R] y))))) (mk0 i) =
      Psh_s.map (leTopS (∏ᶜ fun j ↦ Us ((mk0 i).1 j))).op
        (fst.pullbackSections ℒ.obj ⊤ s) := by
    let x0 : (F_C.obj P).X 0 := (1 : κ) ⊗ₜ[R] y
    have hfan_s0 : ∀ w : C_sm_s.X 0,
        ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom w)) (mk0 i) =
          (strictMonoCechComplexπ Us Psh_s (mk0 i)).hom w := fun w ↦ by
      have hc : eFan_s0.hom ≫ Pi.π Z0 (mk0 i) = strictMonoCechComplexπ Us Psh_s (mk0 i) :=
        IsLimit.conePointUniqueUpToIso_hom_comp _ _ _
      have hproj := LinearMap.congr_fun
        (ModuleCat.hom_ext_iff.mp (ModuleCat.piIsoPi_hom_ker_subtype Z0 (mk0 i)))
        (eFan_s0.hom w)
      have h1 : ((ModuleCat.piIsoPi Z0).hom (eFan_s0.hom w)) (mk0 i) =
          (Pi.π Z0 (mk0 i)).hom (eFan_s0.hom w) := hproj
      rw [h1, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, hc]
    rw [hfan_s0]
    let a0 : Fin 1 → ι := (mk0 i).1
    have ha0_inj : Function.Injective a0 := fun x y _ ↦ Subsingleton.elim x y
    let eSm0 := ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extendXIso eNat
      (rfl : eNat.f 0 = (0 : ℤ))
    have hmap_ext : eX_s0.hom (Φ.f 0 x0) = Φ_nat.f 0 (eSm0.hom (e2.hom.f 0 (φ1.f 0 x0))) := by
      dsimp only [Φ]
      simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply]
      have hext_f := HomologicalComplex.extendMap_f Φ_nat eNat (rfl : eNat.f 0 = (0 : ℤ))
      have hext_app := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hext_f)
        (e2.hom.f 0 (φ1.f 0 x0))
      change (HomologicalComplex.extendMap Φ_nat eNat).f (eNat.f 0)
        (e2.hom.f 0 (φ1.f 0 x0)) = _ at hext_app
      erw [hext_app]
      exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp
        ((C_sm_s.extendXIso eNat (rfl : eNat.f 0 = (0 : ℤ))).inv_hom_id))
        (Φ_nat.f 0 (eSm0.hom (e2.hom.f 0 (φ1.f 0 x0))))
    let z0 : ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).X 0 :=
      (1 : κ) ⊗ₜ[R] (eX_0.hom (ψ.f 0 y))
    have hstep12 : eSm0.hom (e2.hom.f 0 (φ1.f 0 x0)) = z0 := by
      have he2_0 := mapExtendIso_hom_f F C_sm eNat (fun _ _ h ↦ Nat.cast_injective h)
        (rfl : eNat.f 0 = (0 : ℤ))
      have he2_0' : e2.hom.f 0 ≫ eSm0.hom = F.map eX_0.hom := by
        change e2.hom.f (eNat.f 0) ≫ _ = _
        rw [he2_0, Category.assoc, Iso.inv_hom_id, Category.comp_id]
        rfl
      have hcongr := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp he2_0') (φ1.f 0 x0)
      change eSm0.hom (e2.hom.f 0 (φ1.f 0 x0)) = F.map eX_0.hom (F.map (ψ.f 0) x0) at hcongr
      rw [hcongr]
      dsimp only [F, ModuleCat.extendScalars, x0, z0]
      change (LinearMap.baseChange κ eX_0.hom.hom)
          ((LinearMap.baseChange κ (ψ.f 0).hom) (1 ⊗ₜ[R] y)) =
        1 ⊗ₜ[R] (eX_0.hom (ψ.f 0 y))
      simp only [LinearMap.baseChange_tmul]
    rw [hmap_ext, hstep12]
    have hinv : Finset.univ.inversions a0 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro pq hpq
      have hpq_eq : pq.1 = pq.2 := Subsingleton.elim pq.1 pq.2
      rcases Finset.mem_inversions.mp hpq with ⟨_, _, hlt, _⟩
      rw [hpq_eq] at hlt
      exact lt_irrefl _ hlt
    have hsort_π := strictMonoCechComplexπ_fin1_sort U Psh (mk0 i) ha0_inj
    have hfrom := fromStrictMonoCechComplex_app_f_π (U := U) Psh 0 ha0_inj
    rw [hinv, Finset.card_empty, pow_zero, one_zsmul] at hfrom
    change ((fromStrictMonoCechComplex U).app Psh).f 0 ≫ Pi.π _ a0 = _ at hfrom
    rw [hsort_π] at hfrom
    have hcomp_nat :
        Φ_nat.f 0 ≫ strictMonoCechComplexπ Us Psh_s (mk0 i) =
          F.map (strictMonoCechComplexπ U Psh (mk0 i)) ≫
          (sectionsPullbackExtend Hpb.toCommSq ℒ.obj).app (op (∏ᶜ fun j ↦ U (a0 j))) ≫
          Psh_s.map (homOfLE (fst.preimage_finite_product fun j ↦ U (a0 j)).ge).op := by
      dsimp only [Φ_nat]
      simp only [HomologicalComplex.comp_f, Category.assoc]
      rw [toStrictMonoCechComplex_app_f_π Us Psh_s 0 (mk0 i)]
      erw [cechComplexBaseChangeIso_hom_f_π Hpb U ℒ.obj hU 0 a0, ← F.map_comp_assoc, hfrom]
    rw [← ConcreteCategory.comp_apply _ (strictMonoCechComplexπ Us Psh_s (mk0 i)), hcomp_nat]
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply]
    dsimp only [z0]
    have htm1 : F.map (strictMonoCechComplexπ U Psh (mk0 i))
        ((1 : κ) ⊗ₜ[R] (eX_0.hom (ψ.f 0 y))) =
        (1 : κ) ⊗ₜ[R] (strictMonoCechComplexπ U Psh (mk0 i) (eX_0.hom (ψ.f 0 y))) :=
      rfl
    have hsec_eq : strictMonoCechComplexπ U Psh (mk0 i) (eX_0.hom (ψ.f 0 y)) =
        Psh.map (homOfLE (le_top : (∏ᶜ fun j ↦ U (a0 j)) ≤ ⊤)).op (s : Psh.obj (op ⊤)) := by
      have hres_s : ℒ.obj.presheaf.map (homOfLE (le_top : U i ≤ ⊤)).op s = _ := hs_loc i
      have hle_ui : (∏ᶜ fun j ↦ U (a0 j)) ⟶ U i := Pi.π (fun j ↦ U (a0 j)) 0
      have h1 := congrArg (ℒ.obj.presheaf.map hle_ui.op) hres_s
      have hcomp1 : Psh.map (homOfLE (le_top : U i ≤ ⊤)).op ≫ Psh.map hle_ui.op =
          Psh.map (homOfLE (le_top : (∏ᶜ fun j ↦ U (a0 j)) ≤ ⊤)).op := by
        rw [← Functor.map_comp, ← op_comp]
        congr 1
      have hcomp2 : Psh.map (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : U i ≤ U i))).op ≫
          Psh.map hle_ui.op = 𝟙 (Psh.obj (op (∏ᶜ fun j ↦ U (a0 j)))) := by
        rw [← Functor.map_comp, ← op_comp]
        convert Psh.map_id (op (∏ᶜ fun j ↦ U (a0 j)))
      have h1' : Psh.map (homOfLE (le_top : (∏ᶜ fun j ↦ U (a0 j)) ≤ ⊤)).op (s : Psh.obj (op ⊤)) =
          strictMonoCechComplexπ U Psh (mk0 i) (eX_0.hom (ψ.f 0 y)) := by
        calc Psh.map (homOfLE (le_top : (∏ᶜ fun j ↦ U (a0 j)) ≤ ⊤)).op (s : Psh.obj (op ⊤))
            = (Psh.map (homOfLE (le_top : U i ≤ ⊤)).op ≫ Psh.map hle_ui.op)
                (s : Psh.obj (op ⊤)) :=
              (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp1) _).symm
          _ = (Psh.map (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : U i ≤ U i))).op ≫
                Psh.map hle_ui.op)
                (strictMonoCechComplexπ U Psh (mk0 i) (eX_0.hom (ψ.f 0 y))) := h1
          _ = strictMonoCechComplexπ U Psh (mk0 i) (eX_0.hom (ψ.f 0 y)) :=
              LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp2) _
      exact h1'.symm
    rw [htm1, hsec_eq]
    have hpb_adj :
        ((sectionsPullbackExtend Hpb.toCommSq ℒ.obj).app (op (∏ᶜ fun j ↦ U (a0 j))))
          ((1 : κ) ⊗ₜ[R]
            (Psh.map (homOfLE (le_top : (∏ᶜ fun j ↦ U (a0 j)) ≤ ⊤)).op s)) =
        fst.pullbackSections ℒ.obj (∏ᶜ fun j ↦ U (a0 j))
          (ℒ.obj.presheaf.map (homOfLE le_top).op s) := by
      have h1 := extendRestrictScalarsAdj_homEquiv_sectionsPullbackExtend_app_hom_apply Hpb.toCommSq
        ℒ.obj (op (∏ᶜ fun j ↦ U (a0 j))) (ℒ.obj.presheaf.map (homOfLE le_top).op s)
      erw [ModuleCat.extendRestrictScalarsAdj_homEquiv_apply] at h1
      exact h1
    erw [hpb_adj, ← fst.pullbackSections_restrict ℒ.obj ⊤ (homOfLE le_top) s]
    let s_pb : Psh_s.obj (op (fst ⁻¹ᵁ ⊤)) := fst.pullbackSections ℒ.obj ⊤ s
    have hcomp_s :
        Psh_s.map (homOfLE (le_top : fst ⁻¹ᵁ (∏ᶜ fun j ↦ U (a0 j)) ≤ fst ⁻¹ᵁ ⊤)).op ≫
          Psh_s.map (homOfLE (fst.preimage_finite_product fun j ↦ U (a0 j)).ge).op =
          Psh_s.map (leTopS (∏ᶜ fun j ↦ Us ((mk0 i).1 j))).op := by
      rw [← Functor.map_comp, ← op_comp]
      congr 1
    exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp_s) s_pb
  have h1 := hlhs.symm.trans (hcomp_eq.trans hrhs)
  have h2 := congrArg (Psh_s.map
    (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : Us i ≤ Us i))).op) h1
  have hcomp_L :
      Psh_s.map (leTopS (∏ᶜ fun j ↦ Us ((mk0 i).1 j))).op ≫
        Psh_s.map (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : Us i ≤ Us i))).op =
        Psh_s.map (leTopS (Us i)).op := by
    rw [← Functor.map_comp, ← op_comp, Subsingleton.elim
      (Pi.lift (fun _ : Fin 1 ↦ homOfLE (le_rfl : Us i ≤ Us i)) ≫
        leTopS (∏ᶜ fun j ↦ Us ((mk0 i).1 j)))
      (leTopS (Us i))]
  have hL2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp_L)
    (fst.pullbackSections ℒ.obj ⊤ s : Psh_s.obj (op (fst ⁻¹ᵁ ⊤)))
  have hR2 := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp_L)
    (t : Psh_s.obj (op (fst ⁻¹ᵁ ⊤)))
  exact hL2.symm.trans (h2.trans hR2)

/-- If `H¹(𝒳, ℒ) = 0` for an invertible sheaf `ℒ` on a projective flat model `𝒳`
over `K°`, then global sections of `fst^* ℒ` on the special fiber `𝒳_s` lift to
global sections of `ℒ` on `𝒳`. -/
theorem surjective_pullbackSections_specialFiber_of_subsingleton_cohomology_one
    {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (ℒ : InvertibleSheaf 𝒳)
    (hH1 : Subsingleton (Scheme.Modules.Cohomology ℒ.obj 1)) :
    Function.Surjective ((specialFiberFst (NormedField.valuationSubring K) 𝒳).pullbackSections
      ℒ.obj ⊤) := by
  let R := NormedField.valuationSubring K
  let κ := IsLocalRing.ResidueField R
  let fst := specialFiberFst R 𝒳
  let Hpb : IsPullback fst (specialFiber R 𝒳 ↘ Spec (.of κ)) (𝒳 ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))) :=
    IsPullback.of_hasPullback _ _
  have _ : IsProper (𝒳 ↘ Spec (.of R)) := inferInstance
  have _ : CompactSpace 𝒳 := QuasiCompact.compactSpace_of_compactSpace (𝒳 ↘ Spec (.of R))
  have _ : IsSeparated (terminal.from 𝒳) := by
    rw [← Limits.terminal.comp_from (𝒳 ↘ Spec (.of R))]
    exact inferInstanceAs (IsSeparated ((𝒳 ↘ Spec (.of R)) ≫ terminal.from (Spec (.of R))))
  let 𝒰 := 𝒳.affineCover.finiteSubcover
  let _ : Fintype 𝒰.I₀ := Fintype.ofFinite 𝒰.I₀
  let n₀ := Fintype.card 𝒰.I₀
  let ι := ULift.{u} (Fin n₀)
  let _ : LinearOrder ι := LinearOrder.lift' ULift.down ULift.down_injective
  let eIdx : ι ≃ 𝒰.I₀ := Equiv.ulift.trans (Fintype.equivFin 𝒰.I₀).symm
  let U : ι → 𝒳.Opens := fun i ↦ (𝒰.f (eIdx i)).opensRange
  have hU : ∀ s : Finset ι, s.Nonempty → IsAffineOpen (s.inf U) := fun s hs ↦
    IsAffineOpen.finset_inf s hs fun i _ ↦ isAffineOpen_opensRange (𝒰.f (eIdx i))
  have hcover : ⨆ i, U i = ⊤ := by
    rw [← 𝒰.iSup_opensRange]
    exact eIdx.surjective.iSup_comp fun j ↦ (𝒰.f j).opensRange
  let Psh := (Scheme.Modules.sectionsBasePresheafFunctor R).obj ℒ.obj
  let C_sm := (strictMonoCechComplexFunctor U).obj Psh
  let eNat : (ComplexShape.up ℕ).Embedding (ComplexShape.up ℤ) :=
    ComplexShape.embeddingUpNat
  let K_C : CochainComplex (ModuleCat.{u} R) ℤ := C_sm.extend eNat
  have hcard : Nat.card ι = n₀ := by simp [ι]
  have _ : K_C.IsStrictlyGE 0 := isStrictlyGE_cechComplex R U ℒ.obj
  have _ : K_C.IsStrictlyLE (n₀ : ℤ) := isStrictlyLE_cechComplex R U hcard.le ℒ.obj
  have hK_flat (i : ℤ) : Module.Flat R (K_C.X i) := by
    by_cases hex : ∃ n : ℕ, eNat.f n = i
    · obtain ⟨n, hn⟩ := hex
      have _ := flat_strictMonoCechComplex_X (R := R) U hU ℒ n
      exact Module.Flat.of_linearEquiv (C_sm.extendXIso eNat hn).toLinearEquiv
    · have hz := ModuleCat.subsingleton_of_isZero
        (C_sm.isZero_extend_X eNat i (by simpa using hex))
      infer_instance
  have hK_coh (i : ℤ) : Module.IsCoherent R (K_C.homology i) := by
    by_cases hex : ∃ n : ℕ, eNat.f n = i
    · obtain ⟨n, hn⟩ := hex
      have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
      have _ : ℒ.obj.IsFinitePresentation :=
        TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := ℒ.obj)
      have _ : ℒ.obj.IsCoherent := inferInstance
      have _ : Module.IsCoherent R (Scheme.Modules.Cohomology ℒ.obj n) :=
        moduleIsCoherent_cohomology_of_isProjective_flat ℒ.obj n
      have heq' : Scheme.Modules.Cohomology ℒ.obj n ≃ₗ[R] K_C.homology i := by
        subst hn
        exact cohomologyCechComplexEquiv R U hU hcover ℒ.obj n
      exact Module.IsCoherent.of_equiv heq'
    · have hz : IsZero (K_C.homology i) :=
        (C_sm.extend_exactAt eNat i (by simpa using hex)).isZero_homology
      have _ := ModuleCat.subsingleton_of_isZero hz
      have _ : TauCeti.IsCoherentRing R := isCoherentRing_of_valuationRing R
      exact Module.IsCoherent.of_subsingleton R (K_C.homology i)
  obtain ⟨P, ψ, hP_ge, hP_le, hPfinproj, hψ, hψ_bc⟩ :=
    CoherentMumford.exists_quasiIso_finite_projective K_C 0 (n₀ : ℤ) hK_flat hK_coh
  have hP_free : ∀ i : ℤ, Module.Free R (P.X i) := fun i ↦
    have _ := (hPfinproj i).1
    have _ := (hPfinproj i).2
    have _ : IsLocalRing R := ValuationRing.isLocalRing R
    Module.free_of_flat_of_isLocalRing
  have hP_exact1 : Function.Exact (P.d 0 1).hom (P.d 1 2).hom := by
    have hK1_sub : Subsingleton (K_C.homology 1) :=
      (cohomologyCechComplexEquiv R U hU hcover ℒ.obj 1).toEquiv.subsingleton_congr.mp hH1
    have hP1_sub : Subsingleton (P.homology 1) :=
      (asIso (HomologicalComplex.homologyMap ψ 1)).toLinearEquiv.toEquiv.subsingleton_congr.mpr
        hK1_sub
    have hzP1 : IsZero (P.homology 1) := ModuleCat.isZero_of_subsingleton _
    have hex_sc : (P.sc' 0 1 2).Exact := by
      rw [ShortComplex.exact_iff_isZero_homology]
      exact hzP1.of_iso (P.homologyIsoSc' 0 1 2 (by simp) (by simp)).symm
    exact (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact (P.sc' 0 1 2)).mp hex_sc
  let _ : Algebra R κ := (IsLocalRing.residue R).toAlgebra
  let F := ModuleCat.extendScalars.{u, u, u} (algebraMap R κ)
  let F_C := F.mapHomologicalComplex (.up ℤ)
  have _ : QuasiIso (F_C.map ψ) := hψ_bc κ (IsLocalRing.residue R)
  let Us : ι → (specialFiber R 𝒳).Opens := fun i ↦ fst ⁻¹ᵁ U i
  let Psh_s :=
    (Scheme.Modules.sectionsBasePresheafFunctor κ).obj ((Scheme.Modules.pullback fst).obj ℒ.obj)
  let C_ord := (cechComplexFunctor U).obj Psh
  let C_ord_s := (cechComplexFunctor Us).obj Psh_s
  let C_sm_s := (strictMonoCechComplexFunctor Us).obj Psh_s
  let φ1 : F_C.obj P ⟶ F_C.obj K_C := F_C.map ψ
  let e2 : F_C.obj K_C ≅ ((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend eNat :=
    mapExtendIso F C_sm eNat
  let φ3_nat : (F.mapHomologicalComplex (.up ℕ)).obj C_sm ⟶
      (F.mapHomologicalComplex (.up ℕ)).obj C_ord :=
    (F.mapHomologicalComplex (.up ℕ)).map ((fromStrictMonoCechComplex U).app Psh)
  let e4_nat : (F.mapHomologicalComplex (.up ℕ)).obj C_ord ≅ C_ord_s :=
    cechComplexBaseChangeIso Hpb U ℒ.obj hU
  let φ5_nat : C_ord_s ⟶ C_sm_s := (toStrictMonoCechComplex Us).app Psh_s
  have hqi3 : QuasiIso φ3_nat := by
    have heq : φ3_nat = (F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psh)).inv := by
      dsimp [φ3_nat]
      rw [← strictMonoCechComplexHomotopyEquiv_inv]
      rfl
    rw [heq]
    exact (F.mapHomotopyEquiv (strictMonoCechComplexHomotopyEquiv U Psh)).quasiIso_inv
  have hqi5 : QuasiIso φ5_nat := by
    have heq : φ5_nat = (strictMonoCechComplexHomotopyEquiv Us Psh_s).hom :=
      (strictMonoCechComplexHomotopyEquiv_hom Us Psh_s).symm
    rw [heq]
    exact (strictMonoCechComplexHomotopyEquiv Us Psh_s).quasiIso_hom
  let Φ_nat := φ3_nat ≫ e4_nat.hom ≫ φ5_nat
  let Φ : F_C.obj P ⟶ C_sm_s.extend eNat :=
    φ1 ≫ e2.hom ≫ HomologicalComplex.extendMap Φ_nat eNat
  have hqi_ext : QuasiIso (HomologicalComplex.extendMap Φ_nat eNat) := by
    rw [quasiIso_iff]
    intro i'
    by_cases hex : ∃ n : ℕ, eNat.f n = i'
    · obtain ⟨n, hn⟩ := hex
      have hsq := HomologicalComplex.extendHomologyIso_hom_naturality Φ_nat eNat hn
      have : HomologicalComplex.homologyMap (HomologicalComplex.extendMap Φ_nat eNat) i' =
          (HomologicalComplex.extendHomologyIso _ eNat hn).hom ≫
            HomologicalComplex.homologyMap Φ_nat n ≫
            (HomologicalComplex.extendHomologyIso _ eNat hn).inv := by
        rw [← Category.assoc, Iso.eq_comp_inv]
        exact hsq
      rw [quasiIsoAt_iff_isIso_homologyMap, this]
      infer_instance
    · have hz1 :
          IsZero ((((F.mapHomologicalComplex (.up ℕ)).obj C_sm).extend eNat).homology i') :=
        (HomologicalComplex.extend_exactAt _ eNat i' (by simpa using hex)).isZero_homology
      have hz2 : IsZero ((C_sm_s.extend eNat).homology i') :=
        (HomologicalComplex.extend_exactAt _ eNat i' (by simpa using hex)).isZero_homology
      rw [quasiIsoAt_iff_isIso_homologyMap]
      exact ⟨⟨0, hz1.eq_of_src _ _, hz2.eq_of_src _ _⟩⟩
  have hqi_Φ : QuasiIso Φ := inferInstance
  have _ : CochainComplex.IsStrictlyGE (F_C.obj P) 0 := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro i hi
    exact F.map_isZero (P.isZero_of_isStrictlyGE 0 i hi)
  have _ : CochainComplex.IsStrictlyGE (C_sm_s.extend eNat) 0 := isStrictlyGE_cechComplex κ Us _
  intro t
  let res_t := specialFiberCechRes ℒ Us t
  have hres_t_cycle := specialFiberCechRes_mem_ker ℒ Us t
  have hΦ_bij : Function.Bijective (HomologicalComplex.homologyMap Φ 0) :=
    ⟨(ModuleCat.mono_iff_injective _).mp inferInstance,
     (ModuleCat.epi_iff_surjective _).mp inferInstance⟩
  obtain ⟨x, hx0_eq⟩ :=
    (hΦ_bij.2.comp (kerToHomology_surjective (F_C.obj P)))
      (kerToHomology (C_sm_s.extend eNat) ⟨res_t, hres_t_cycle⟩)
  have hx_val : Φ.f 0 x.1 = res_t := by
    have hnat := kerToHomology_naturality Φ x
    have h1 : kerToHomology (C_sm_s.extend eNat) ⟨Φ.f 0 x.1, _⟩ =
        kerToHomology (C_sm_s.extend eNat) ⟨res_t, hres_t_cycle⟩ :=
      hnat.symm.trans hx0_eq
    exact congrArg Subtype.val (kerToHomology_injective (C_sm_s.extend eNat) h1)
  have hx_ker : x.1 ∈ LinearMap.ker (LinearMap.baseChange κ (P.d 0 1).hom) := by
    change x.1 ∈ LinearMap.ker ((F_C.obj P).d 0 1).hom
    exact x.2
  have _ := (hPfinproj 0).1
  have _ := (hPfinproj 1).1
  have _ := hP_free 1
  have _ := hP_free 2
  obtain ⟨y, hy_ker, hy_eq⟩ := kernel_extendScalars_surj_of_exact_free (IsLocalRing.residue R)
    IsLocalRing.residue_surjective (P.d 0 1).hom (P.d 1 2).hom hP_exact1 x.1 hx_ker
  let z : K_C.X 0 := ψ.f 0 y
  have hz_ker : z ∈ LinearMap.ker (K_C.d 0 1).hom := by
    rw [LinearMap.mem_ker]
    have hcd := congrArg (fun f ↦ f y) (ModuleCat.hom_ext_iff.mp (ψ.comm 0 1))
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hcd ⊢
    dsimp only [z]
    rw [hcd, LinearMap.mem_ker.mp hy_ker, map_zero]
  let eX_0 : K_C.X 0 ≅ C_sm.X 0 := HomologicalComplex.extendXIso C_sm eNat rfl
  have hdz : C_sm.d 0 1 (eX_0.hom z) = 0 := by
    have h1 : (C_sm.extend eNat).d (eNat.f 0) (eNat.f 1) z = 0 := LinearMap.mem_ker.mp hz_ker
    rw [HomologicalComplex.extend_d_eq C_sm eNat (rfl : eNat.f 0 = 0) (rfl : eNat.f 1 = 1)] at h1
    have h1' : (ConcreteCategory.hom
        (HomologicalComplex.extendXIso C_sm eNat (rfl : eNat.f 1 = 1)).inv)
        (C_sm.d 0 1 (eX_0.hom z)) = 0 := h1
    rw [← map_zero (ConcreteCategory.hom
      (HomologicalComplex.extendXIso C_sm eNat (rfl : eNat.f 1 = 1)).inv)] at h1'
    exact (ModuleCat.mono_iff_injective
      (HomologicalComplex.extendXIso C_sm eNat (rfl : eNat.f 1 = 1)).inv).mp
      inferInstance h1'
  obtain ⟨s, hs_loc⟩ := strictMonoCechComplex_glue_of_cycle ℒ U hcover (eX_0.hom z) hdz
  have hΦ_eq : Φ.f 0 ((1 : κ) ⊗ₜ[R] y) = res_t := by
    erw [hy_eq]
    exact hx_val
  exact ⟨s, specialFiber_section_eq_of_cech_lift ℒ U hU hcover t P ψ y s hs_loc hΦ_eq⟩

/-- For any invertible sheaf `M` and very ample invertible sheaf `ℋ` on a projective flat model
`𝒳` over `K°`, global sections of `fst^* (M ⊗ ℋ^m)` on the special fiber lift to global
sections on `𝒳` for all sufficiently large `m`. -/
theorem surjective_pullbackSections_specialFiber_of_isVeryAmple
    {K : Type u} [NormedField K] [IsUltrametricDist K]
    (𝒳 : Scheme.{u}) [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))]
    [𝒳.IsProjectiveOver (NormedField.valuationSubring K)]
    [Flat (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))]
    (M ℋ : InvertibleSheaf 𝒳) (hℋ : ℋ.IsVeryAmple (NormedField.valuationSubring K)) :
    ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
      Function.Surjective ((specialFiberFst (NormedField.valuationSubring K) 𝒳).pullbackSections
        (M.tensorProduct (ℋ.npow m)).obj ⊤) := by
  let R := NormedField.valuationSubring K
  have _ : 𝒳.IsOkaCoherent := isOkaCoherent_of_isProjective_flat (R := R)
  have _ : M.obj.IsFinitePresentation :=
    TauCeti.SheafOfModules.IsInvertible.isFinitePresentation (M := M.obj)
  have _ : M.obj.IsCoherent := inferInstance
  obtain ⟨m₀, hm₀⟩ := ValSerre.serre_vanishing_of_isVeryAmple_valuation R M.obj ℋ hℋ
  refine ⟨m₀, fun m hm ↦ ?_⟩
  have hH1 : Subsingleton (Scheme.Modules.Cohomology (M.tensorProduct (ℋ.npow m)).obj 1) := by
    rw [ProperFiniteness.subsingleton_cohomology_iff_of_iso
      (InvertibleSheaf.tensorProductObjIso M (ℋ.npow m)) 1]
    exact hm₀ m hm 1 zero_lt_one
  exact surjective_pullbackSections_specialFiber_of_subsingleton_cohomology_one
    𝒳 (M.tensorProduct (ℋ.npow m)) hH1

end SurjectiveLifting

end AlgebraicGeometry.ValComponentEval
