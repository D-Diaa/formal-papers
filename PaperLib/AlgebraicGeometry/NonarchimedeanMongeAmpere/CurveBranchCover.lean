module

public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveBranchGlue
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.CurveDegree
public import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.AbhyankarFiniteness
public import PaperLib.AlgebraicGeometry.Picard.Ample

import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.ModelExistence
import PaperLib.AlgebraicGeometry.NonarchimedeanMongeAmpere.GP.NagataDomination
import TauCeti.AlgebraicGeometry.Scheme.Regular.Scheme
import TauCeti.RingTheory.Valuation.AlgebraicExtension
import TauCeti.RingTheory.Valuation.LocalSubring

/-!
# Branch Separation via Finite Birational Projective Covers

Given a projective/ample integral proper flat model `(𝒳, j, A)` of a regular proper
`1`-dimensional curve `X` over `K`, constructs `exists_finite_birational_adjoin`: a finite
birational cover `π : 𝒳' ⟶ 𝒳` adjoining an element `h ∈ 𝒳.functionField` integral over
`𝒪_{𝒳, η}` (and isomorphic over `X` since `X` is regular).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry
open AlgebraicGeometry.CurveDegree AlgebraicGeometry.FiberMultiplicity
open AlgebraicGeometry.GraphCompactification

namespace AlgebraicGeometry.CurveBranchCover

section FiniteBirationalAdjoin

private lemma exists_common_open_sections {𝒳 : Scheme.{u}} {x : 𝒳} :
    ∀ {k : ℕ} (c : Fin k → 𝒳.presheaf.stalk x),
      ∃ (W : 𝒳.Opens) (hxW : x ∈ W) (a : Fin k → Γ(𝒳, W)),
        ∀ i : Fin k, 𝒳.presheaf.germ W x hxW (a i) = c i
  | 0, _ => ⟨⊤, trivial, Fin.elim0, fun i ↦ i.elim0⟩
  | k + 1, c => by
    obtain ⟨W₀, hxW₀, a₀, ha₀⟩ := exists_common_open_sections (fun i : Fin k ↦ c i.castSucc)
    obtain ⟨W₁, hxW₁, b, hb⟩ := 𝒳.presheaf.exists_germ_eq (c (Fin.last k))
    let W := W₀ ⊓ W₁
    have hxW : x ∈ W := ⟨hxW₀, hxW₁⟩
    refine ⟨W, hxW, Fin.snoc (fun i ↦ 𝒳.presheaf.map (Opens.infLELeft W₀ W₁).op (a₀ i))
      (𝒳.presheaf.map (Opens.infLERight W₀ W₁).op b), fun i ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.snoc_last]
      calc 𝒳.presheaf.germ W x hxW (𝒳.presheaf.map (Opens.infLERight W₀ W₁).op b)
          = 𝒳.presheaf.germ W₁ x hxW₁ b := TopCat.Presheaf.germ_res_apply _ _ _ _ _
        _ = c (Fin.last k) := hb
    · rw [Fin.snoc_castSucc]
      calc 𝒳.presheaf.germ W x hxW (𝒳.presheaf.map (Opens.infLELeft W₀ W₁).op (a₀ j))
          = 𝒳.presheaf.germ W₀ x hxW₀ (a₀ j) := TopCat.Presheaf.germ_res_apply _ _ _ _ _
        _ = c j.castSucc := ha₀ j

private lemma isIntegral_germ_of_stalk {𝒳 : Scheme.{u}} [IsIntegral 𝒳] {x : 𝒳}
    {U : 𝒳.Opens} (hxU : x ∈ U) {h : 𝒳.functionField}
    (hh : _root_.IsIntegral (𝒳.presheaf.stalk x) h) :
    ∃ (W : 𝒳.Opens) (_ : x ∈ W) (_ : W ≤ U),
      let _ : Nonempty W := ⟨⟨x, ‹_›⟩⟩
      _root_.IsIntegral Γ(𝒳, W) h := by
  obtain ⟨P, hP_monic, hP_eval⟩ := hh
  let d := P.natDegree
  obtain ⟨W₀, hxW₀, a, ha⟩ := exists_common_open_sections (fun i : Fin d ↦ P.coeff i.1)
  let W := W₀ ⊓ U
  have hxW : x ∈ W := ⟨hxW₀, hxU⟩
  have hW_ne : Nonempty W := ⟨(⟨x, hxW⟩ : W)⟩
  refine ⟨W, hxW, inf_le_right, ?_⟩
  let b : Fin d → Γ(𝒳, W) := fun i ↦ 𝒳.presheaf.map (Opens.infLELeft W₀ U).op (a i)
  let Q : Polynomial Γ(𝒳, W) :=
    Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)
  have hQ_monic : Q.Monic := by
    refine Polynomial.monic_X_pow_add ?_
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr ?_
    intro i _
    calc (Polynomial.C (b i) * Polynomial.X ^ (i : ℕ)).degree
        ≤ (Polynomial.C (b i)).degree + (Polynomial.X ^ (i : ℕ)).degree :=
          Polynomial.degree_mul_le _ _
      _ ≤ 0 + (i : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (i : ℕ))
      _ < d := by simp
  refine ⟨Q, hQ_monic, ?_⟩
  have hcoeff : ∀ i : Fin d, 𝒳.germToFunctionField W (b i) =
      algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField (P.coeff i.1) := fun i ↦ by
    have hgerm : 𝒳.presheaf.germ W x hxW (b i) = P.coeff i.1 := by
      dsimp only [b]
      rw [TopCat.Presheaf.germ_res_apply]
      exact ha i
    rw [← Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hxW (b i), hgerm]
  have hsum_P : h ^ d + ∑ i : Fin d,
      algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField (P.coeff i.1) * h ^ (i : ℕ) = 0 := by
    have hev := hP_eval
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
      hP_monic.coeff_natDegree, map_one, one_mul, add_comm] at hev
    rw [← hev]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
  change (Polynomial.eval₂RingHom (algebraMap Γ(𝒳, W) 𝒳.functionField) h) Q = 0
  rw [show Q = Polynomial.X ^ d + ∑ i : Fin d, Polynomial.C (b i) * Polynomial.X ^ (i : ℕ) from rfl]
  rw [map_add, map_pow, map_sum]
  have hX : Polynomial.eval₂RingHom (algebraMap Γ(𝒳, W) 𝒳.functionField) h Polynomial.X = h :=
    Polynomial.eval₂_X _ h
  rw [hX]
  calc h ^ d + ∑ i : Fin d,
        (Polynomial.eval₂RingHom (algebraMap Γ(𝒳, W) 𝒳.functionField) h)
          (Polynomial.C (b i) * Polynomial.X ^ (i : ℕ))
      = h ^ d + ∑ i : Fin d,
          algebraMap (𝒳.presheaf.stalk x) 𝒳.functionField (P.coeff i.1) * h ^ (i : ℕ) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_mul, map_pow, hX]
        have hC : Polynomial.eval₂RingHom (algebraMap Γ(𝒳, W) 𝒳.functionField) h
            (Polynomial.C (b i)) = algebraMap Γ(𝒳, W) 𝒳.functionField (b i) :=
          Polynomial.eval₂_C _ _
        rw [hC]
        congr 1
        exact hcoeff i
    _ = 0 := hsum_P

private lemma isIntegral_of_le {𝒳 : Scheme.{u}} [IsIntegral 𝒳] {U V : 𝒳.Opens}
    [Nonempty U] [Nonempty V] (hle : V ≤ U) {h : 𝒳.functionField}
    (hh : _root_.IsIntegral Γ(𝒳, U) h) :
    _root_.IsIntegral Γ(𝒳, V) h := by
  let _ : Algebra Γ(𝒳, U) Γ(𝒳, V) := (𝒳.presheaf.map (homOfLE hle).op).hom.toAlgebra
  have : IsScalarTower Γ(𝒳, U) Γ(𝒳, V) 𝒳.functionField := .of_algebraMap_eq' <| by
    ext r
    simp [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply]
  exact hh.tower_top

private lemma exists_ample_nonempty_cover_with_integral {𝒳 : Scheme.{u}} [IsIntegral 𝒳]
    (A : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    (η : 𝒳) {h : 𝒳.functionField} (hh : _root_.IsIntegral (𝒳.presheaf.stalk η) h) :
    ∃ (M r : ℕ) (_ : 0 < M) (s : Fin (r + 1) → Γ((InvertibleSheaf.npow A M).obj, ⊤)),
      (∀ i, IsAffineOpen ((InvertibleSheaf.npow A M).obj.nonvanishingLocus (s i))) ∧
      (∀ i, Nonempty ((InvertibleSheaf.npow A M).obj.nonvanishingLocus (s i))) ∧
      (⨆ i, (InvertibleSheaf.npow A M).obj.nonvanishingLocus (s i) = ⊤) ∧
      η ∈ (InvertibleSheaf.npow A M).obj.nonvanishingLocus (s 0) ∧
      ∃ (_ : Nonempty ((InvertibleSheaf.npow A M).obj.nonvanishingLocus (s 0))),
        _root_.IsIntegral Γ(𝒳, (InvertibleSheaf.npow A M).obj.nonvanishingLocus (s 0)) h := by
  classical
  have : CompactSpace 𝒳 := hA.compactSpace
  obtain ⟨W, hηW, _, hhW⟩ := isIntegral_germ_of_stalk (x := η) (U := ⊤) trivial hh
  obtain ⟨m₀, hm₀, L₀, hL₀, t₀, hηt₀, ht₀W, ht₀aff⟩ :=
    hA.exists_mem_nonvanishingLocus_le (U := W) hηW
  have hpt : ∀ z : 𝒳, ∃ (m : ℕ) (_ : 0 < m) (L : InvertibleSheaf 𝒳)
      (_ : LineBundleClass.mk L = LineBundleClass.mk A ^ m) (t : Γ(L.obj, ⊤)),
      z ∈ L.obj.nonvanishingLocus t ∧ IsAffineOpen (L.obj.nonvanishingLocus t) := by
    intro z
    obtain ⟨m, hm, L, hL, t, hzt, htaff⟩ := hA.exists_isAffineOpen_nonvanishingLocus z
    exact ⟨m, hm, L, hL, t, hzt, htaff⟩
  choose mz hmz Lz hLz tz hztz htz_aff using hpt
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover
    (fun z : 𝒳 ↦ ((Lz z).obj.nonvanishingLocus (tz z) : Set 𝒳))
    (fun z ↦ ((Lz z).obj.nonvanishingLocus (tz z)).isOpen)
    (fun z _ ↦ Set.mem_iUnion.mpr ⟨z, hztz z⟩)
  let S_ne := S.filter (fun z ↦ (Lz z).obj.nonvanishingLocus (tz z) |>.carrier.Nonempty)
  let M : ℕ := m₀ * ∏ z ∈ S_ne, mz z
  have hM_pos : 0 < M := Nat.mul_pos hm₀ (Finset.prod_pos fun z hz ↦ hmz z)
  let L_list := S_ne.toList
  let r := L_list.length
  let E := InvertibleSheaf.npow A M
  have h_zero : ∃ s₀ : Γ(E.obj, ⊤),
      E.obj.nonvanishingLocus s₀ = L₀.obj.nonvanishingLocus t₀ := by
    let q₀ := M / m₀
    have hdvd : m₀ ∣ M := dvd_mul_right m₀ _
    have hq₀_pos : 0 < q₀ := Nat.div_pos (Nat.le_of_dvd hM_pos hdvd) hm₀
    have hmul : m₀ * q₀ = M := Nat.mul_div_cancel' hdvd
    let P₀ := InvertibleSheaf.npow L₀ q₀
    let u₀ : Γ(P₀.obj, ⊤) := InvertibleSheaf.npowSection L₀ q₀ ⊤ t₀
    have hmk : LineBundleClass.mk P₀ = LineBundleClass.mk E := by
      rw [InvertibleSheaf.mk_npow, hL₀, InvertibleSheaf.mk_npow, ← pow_mul, hmul]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    refine ⟨e.hom.app ⊤ u₀, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos L₀ hq₀_pos ⊤ t₀]
  have h_item : ∀ z ∈ S_ne, ∃ sz : Γ(E.obj, ⊤),
      E.obj.nonvanishingLocus sz = (Lz z).obj.nonvanishingLocus (tz z) := by
    intro z hz
    let qz := M / mz z
    have hdvd : mz z ∣ M := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem mz hz) m₀
    have hqz_pos : 0 < qz := Nat.div_pos (Nat.le_of_dvd hM_pos hdvd) (hmz z)
    have hmul : mz z * qz = M := Nat.mul_div_cancel' hdvd
    let Pz := InvertibleSheaf.npow (Lz z) qz
    let uz : Γ(Pz.obj, ⊤) := InvertibleSheaf.npowSection (Lz z) qz ⊤ (tz z)
    have hmk : LineBundleClass.mk Pz = LineBundleClass.mk E := by
      rw [InvertibleSheaf.mk_npow, hLz z, InvertibleSheaf.mk_npow, ← pow_mul, hmul]
    obtain ⟨e⟩ := LineBundleClass.mk_eq_mk_iff.mp hmk
    refine ⟨e.hom.app ⊤ uz, ?_⟩
    rw [Scheme.Modules.nonvanishingLocus_hom_app,
      InvertibleSheaf.nonvanishingLocus_npowSection_of_pos (Lz z) hqz_pos ⊤ (tz z)]
  choose s₀ hs₀ using h_zero
  choose sz hsz using h_item
  let f_tail : Fin r → Γ(E.obj, ⊤) := fun k ↦
    sz (L_list[k.1]'k.2) (Finset.mem_toList.mp (List.getElem_mem k.2))
  let s : Fin (r + 1) → Γ(E.obj, ⊤) := Fin.cons s₀ f_tail
  have h0_eq : E.obj.nonvanishingLocus (s 0) = L₀.obj.nonvanishingLocus t₀ := hs₀
  have hη0 : η ∈ E.obj.nonvanishingLocus (s 0) := h0_eq ▸ hηt₀
  have h0_ne : Nonempty (E.obj.nonvanishingLocus (s 0)) := ⟨⟨η, hη0⟩⟩
  refine ⟨M, r, hM_pos, s, fun i ↦ ?_, fun i ↦ ?_, ?_, hη0, h0_ne, ?_⟩
  · refine Fin.cases (h0_eq ▸ ht₀aff) (fun k ↦ ?_) i
    simp only [s, Fin.cons_succ, f_tail]
    rw [hsz]
    exact htz_aff _
  · refine Fin.cases ⟨⟨η, hη0⟩⟩ (fun k ↦ ?_) i
    simp only [s, Fin.cons_succ, f_tail]
    rw [hsz]
    have hmem : L_list[k.1]'k.2 ∈ S_ne := Finset.mem_toList.mp (List.getElem_mem k.2)
    exact Set.nonempty_coe_sort.mpr (Finset.mem_filter.mp hmem).2
  · rw [eq_top_iff]
    intro x _
    obtain ⟨z, hzS, hxz⟩ := Set.mem_iUnion₂.mp (hS (Set.mem_univ x))
    have hz_ne : z ∈ S_ne := Finset.mem_filter.mpr ⟨hzS, ⟨x, hxz⟩⟩
    obtain ⟨k, hk, hzk⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hz_ne)
    refine Opens.mem_iSup.mpr ⟨Fin.succ ⟨k, hk⟩, ?_⟩
    simp only [s, Fin.cons_succ, f_tail]
    rw [hsz]
    have hzk' : L_list[k] = z := hzk
    rw [hzk']
    exact hxz
  · have hle : E.obj.nonvanishingLocus (s 0) ≤ W := h0_eq.symm ▸ ht₀W
    have : Nonempty W := ⟨⟨η, hηW⟩⟩
    exact isIntegral_of_le hle hhW


private lemma unit_ratio_of_nonvanishing {𝒳 : Scheme.{u}} (E : InvertibleSheaf 𝒳)
    (s₁ s₂ : Γ(E.obj, ⊤)) (V : 𝒳.Opens) (hV₁ : V ≤ E.obj.nonvanishingLocus s₁)
    (hV₂ : V ≤ E.obj.nonvanishingLocus s₂) :
    ∃ v : (Γ(𝒳, V))ˣ,
      (v : Γ(𝒳, V)) • E.obj.presheaf.map V.leTop.op s₁ = E.obj.presheaf.map V.leTop.op s₂ := by
  have h1 : V ≤ E.obj.nonvanishingLocus (E.obj.presheaf.map V.leTop.op s₁) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hV₁
  have h2 : V ≤ E.obj.nonvanishingLocus (E.obj.presheaf.map V.leTop.op s₂) := by
    rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl hV₂
  obtain ⟨a, ha⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus h1
    (E.obj.presheaf.map V.leTop.op s₂)
  obtain ⟨b, hb⟩ := Scheme.Modules.surjective_smul_of_le_nonvanishingLocus h2
    (E.obj.presheaf.map V.leTop.op s₁)
  dsimp only at ha hb
  have hab : a * b = 1 := by
    refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus h2 ?_
    dsimp only
    rw [mul_smul, hb, ha, one_smul]
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩


private lemma isDominant_of_openImm {X Y : Scheme.{u}} [IrreducibleSpace Y]
    [Nonempty X] (f : X ⟶ Y) [IsOpenImmersion f] : IsDominant f :=
  ⟨f.isOpenEmbedding.isOpen_range.dense ⟨f (Classical.arbitrary X), ⟨_, rfl⟩⟩⟩

private lemma isDominant_of_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsDominant (f ≫ g)] : IsDominant g := by
  refine ⟨denseRange_iff_closure_range.mpr (Set.eq_univ_iff_forall.mpr fun z ↦ ?_)⟩
  exact closure_mono (Set.range_comp_subset_range f g)
    ((IsDominant.denseRange (f := f ≫ g)).closure_range ▸ Set.mem_univ z)


public theorem exists_finite_birational_adjoin {K : Type u} [NontriviallyNormedField K]
    [IsUltrametricDist K] {X 𝒳 : Scheme.{u}} [X.Over (Spec (.of K))] [IsIntegral X] [IsRegular X]
    [𝒳.Over (Spec (.of (NormedField.valuationSubring K)))] [IsIntegral 𝒳]
    {j : X ⟶ 𝒳} (h𝒳 : IsProperFlatModelOver K X 𝒳 j)
    (A : InvertibleSheaf 𝒳) (hA : (LineBundleClass.mk A).IsAmple)
    (η : 𝒳) {h : 𝒳.functionField} (hh : _root_.IsIntegral (𝒳.presheaf.stalk η) h) :
    ∃ (𝒳' : Scheme.{u}) (_ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))))
      (_ : IsIntegral 𝒳') (π : 𝒳' ⟶ 𝒳) (_ : IsDominant π) (j' : X ⟶ 𝒳')
      (_ : IsProperFlatModelOver K X 𝒳' j') (A' : InvertibleSheaf 𝒳'),
      IsFinite π ∧ IsIso π.functionFieldMap ∧
      π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) =
        𝒳' ↘ Spec (.of (NormedField.valuationSubring K)) ∧
      j' ≫ π = j ∧ (LineBundleClass.mk A').IsAmple ∧
      ∀ η' : 𝒳', π η' = η →
        (π.functionFieldMap.hom h) ∈
          Set.range (algebraMap (𝒳'.presheaf.stalk η') 𝒳'.functionField) := by
  classical
  have _ : IsOpenImmersion j := isOpenImmersion_of_isProperFlatModelOver K h𝒳
  obtain ⟨M, r, hM_pos, s, hs_aff, hs_ne, hs_cov, hη0, h0_ne, hh0⟩ :=
    exists_ample_nonempty_cover_with_integral A hA η hh
  let E := InvertibleSheaf.npow A M
  let U : Fin (r + 1) → 𝒳.Opens := fun i ↦ E.obj.nonvanishingLocus (s i)
  have hf_ex : ∀ i : Fin (r + 1), ∃ fi : Γ(𝒳, U i),
      fi • E.obj.presheaf.map (U i).leTop.op (s i) =
        E.obj.presheaf.map (U i).leTop.op (s 0) := by
    intro i
    have hle : U i ≤ E.obj.nonvanishingLocus (E.obj.presheaf.map (U i).leTop.op (s i)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl le_rfl
    exact Scheme.Modules.surjective_smul_of_le_nonvanishingLocus hle
      (E.obj.presheaf.map (U i).leTop.op (s 0))
  let f : ∀ i : Fin (r + 1), Γ(𝒳, U i) :=
    fun i ↦ if i = 0 then 1 else Classical.choose (hf_ex i)
  have hf0 : f 0 = 1 := by simp [f]
  have hf : ∀ i : Fin (r + 1),
      f i • E.obj.presheaf.map (U i).leTop.op (s i) =
        E.obj.presheaf.map (U i).leTop.op (s 0) := by
    intro i
    dsimp only [f]
    split_ifs with hi
    · subst hi; exact one_smul _ _
    · exact Classical.choose_spec (hf_ex i)
  have hbasic : ∀ i : Fin (r + 1), 𝒳.basicOpen (f i) = U i ⊓ U 0 := fun i ↦ by
    calc 𝒳.basicOpen (f i)
        = 𝒳.basicOpen (f i) ⊓ U i := (inf_of_le_left (𝒳.basicOpen_le (f i))).symm
      _ = 𝒳.basicOpen (f i) ⊓
            E.obj.nonvanishingLocus (E.obj.presheaf.map (U i).leTop.op (s i)) := by
          rw [Scheme.Modules.nonvanishingLocus_map, inf_idem]
      _ = E.obj.nonvanishingLocus (f i • E.obj.presheaf.map (U i).leTop.op (s i)) :=
          (Scheme.Modules.nonvanishingLocus_smul (f i) _).symm
      _ = E.obj.nonvanishingLocus (E.obj.presheaf.map (U i).leTop.op (s 0)) := by rw [hf i]
      _ = U i ⊓ U 0 := by rw [Scheme.Modules.nonvanishingLocus_map]
  obtain ⟨P, hP_monic, hP_eval⟩ := hh0
  let d := P.natDegree
  have hclear_ex : ∀ (i : Fin (r + 1)) (m : Fin d), ∃ (n : ℕ) (a : Γ(𝒳, U i)),
      (𝒳.germToFunctionField (U i) (f i)) ^ n *
          𝒳.germToFunctionField (U 0) (P.coeff m.1) =
        𝒳.germToFunctionField (U i) a := by
    intro i m
    have hle0 : 𝒳.basicOpen (f i) ≤ U 0 := by rw [hbasic i]; exact inf_le_right
    let _ := (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (f i))).op).hom.toAlgebra
    have h_away := (hs_aff i).isLocalization_basicOpen (f i)
    let c : Γ(𝒳, 𝒳.basicOpen (f i)) :=
      𝒳.presheaf.map (homOfLE hle0).op (P.coeff m.1)
    obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj (f i) c
    refine ⟨n, a, ?_⟩
    have hne_i : Nonempty (U i) := hs_ne i
    have hne_fi : Nonempty (𝒳.basicOpen (f i)) := by
      rw [hbasic i]
      exact ⟨⟨genericPoint 𝒳,
        (genericPoint_specializes (hs_ne i).some.1).mem_open (U i).isOpen (hs_ne i).some.2,
        (genericPoint_specializes h0_ne.some.1).mem_open (U 0).isOpen h0_ne.some.2⟩⟩
    have hcomm := congrArg (𝒳.germToFunctionField (𝒳.basicOpen (f i))) hn
    rw [map_mul, map_pow] at hcomm
    have hgc : 𝒳.germToFunctionField (𝒳.basicOpen (f i)) c =
        𝒳.germToFunctionField (U 0) (P.coeff m.1) := by
      change 𝒳.presheaf.germ (𝒳.basicOpen (f i)) (genericPoint 𝒳) _
          (𝒳.presheaf.map (homOfLE hle0).op (P.coeff m.1)) =
        𝒳.presheaf.germ (U 0) (genericPoint 𝒳) _ (P.coeff m.1)
      rw [← ConcreteCategory.comp_apply, 𝒳.presheaf.germ_res]
    have hgf : 𝒳.germToFunctionField (𝒳.basicOpen (f i))
          (algebraMap Γ(𝒳, U i) Γ(𝒳, 𝒳.basicOpen (f i)) (f i)) =
        𝒳.germToFunctionField (U i) (f i) := by
      change 𝒳.presheaf.germ (𝒳.basicOpen (f i)) (genericPoint 𝒳) _
          (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (f i))).op (f i)) =
        𝒳.presheaf.germ (U i) (genericPoint 𝒳) _ (f i)
      rw [← ConcreteCategory.comp_apply, 𝒳.presheaf.germ_res]
    have hga : 𝒳.germToFunctionField (𝒳.basicOpen (f i))
          (algebraMap Γ(𝒳, U i) Γ(𝒳, 𝒳.basicOpen (f i)) a) =
        𝒳.germToFunctionField (U i) a := by
      change 𝒳.presheaf.germ (𝒳.basicOpen (f i)) (genericPoint 𝒳) _
          (𝒳.presheaf.map (homOfLE (𝒳.basicOpen_le (f i))).op a) =
        𝒳.presheaf.germ (U i) (genericPoint 𝒳) _ a
      rw [← ConcreteCategory.comp_apply, 𝒳.presheaf.germ_res]
    rw [hgc, hgf, hga, mul_comm] at hcomm
    exact hcomm
  choose n_clr a_clr ha_clr using hclear_ex
  let N : ℕ := Finset.univ.sup (fun i ↦ Finset.univ.sup (n_clr i))
  let h_loc : Fin (r + 1) → 𝒳.functionField :=
    fun i ↦ (𝒳.germToFunctionField (U i) (f i)) ^ N * h
  have hh_loc0 : h_loc 0 = h := by
    dsimp only [h_loc]
    rw [hf0, map_one, one_pow, one_mul]
  have hh_int : ∀ i : Fin (r + 1), let _ := hs_ne i; _root_.IsIntegral Γ(𝒳, U i) (h_loc i) := by
    intro i
    have hne_i : Nonempty (U i) := hs_ne i
    let b : Fin d → Γ(𝒳, U i) :=
      fun m ↦ (f i) ^ ((d - m.1) * N - n_clr i m) * a_clr i m
    let Q : Polynomial Γ(𝒳, U i) :=
      Polynomial.X ^ d + ∑ m : Fin d, Polynomial.C (b m) * Polynomial.X ^ (m : ℕ)
    have hQ_monic : Q.Monic := by
      refine Polynomial.monic_X_pow_add ?_
      refine (Polynomial.degree_sum_le _ _).trans_lt ?_
      refine (Finset.sup_lt_iff (WithBot.bot_lt_coe d)).mpr ?_
      intro m _
      calc (Polynomial.C (b m) * Polynomial.X ^ (m : ℕ)).degree
          ≤ (Polynomial.C (b m)).degree + (Polynomial.X ^ (m : ℕ)).degree :=
            Polynomial.degree_mul_le _ _
        _ ≤ 0 + (m : ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le _)
        _ < d := by simp
    refine ⟨Q, hQ_monic, ?_⟩
    have hX : Polynomial.eval₂RingHom (𝒳.germToFunctionField (U i)).hom (h_loc i)
        Polynomial.X = h_loc i := Polynomial.eval₂_X _ _
    have hsum_P : h ^ d + ∑ m : Fin d,
        𝒳.germToFunctionField (U 0) (P.coeff m.1) * h ^ (m : ℕ) = 0 := by
      have hev := hP_eval
      rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ,
        hP_monic.coeff_natDegree, map_one, one_mul, add_comm] at hev
      change h ^ d + ∑ x ∈ Finset.range d,
        𝒳.germToFunctionField (U 0) (P.coeff x) * h ^ x = 0 at hev
      rw [← Fin.sum_univ_eq_sum_range] at hev
      exact hev
    change (Polynomial.eval₂RingHom (𝒳.germToFunctionField (U i)).hom (h_loc i)) Q = 0
    rw [show Q = Polynomial.X ^ d + ∑ m : Fin d, Polynomial.C (b m) * Polynomial.X ^ (m : ℕ)
        from rfl, map_add, map_pow, map_sum, hX]
    let gf := 𝒳.germToFunctionField (U i) (f i)
    have hterm : ∀ m : Fin d,
        (Polynomial.eval₂RingHom (𝒳.germToFunctionField (U i)).hom (h_loc i))
          (Polynomial.C (b m) * Polynomial.X ^ (m : ℕ)) =
        gf ^ (d * N) * (𝒳.germToFunctionField (U 0) (P.coeff m.1) * h ^ (m : ℕ)) := by
      intro m
      simp only [map_mul, map_pow, hX, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      have hnle : n_clr i m ≤ (d - m.1) * N := by
        have h1 : n_clr i m ≤ N :=
          (Finset.le_sup (Finset.mem_univ m)).trans
            (Finset.le_sup (f := fun j ↦ Finset.univ.sup (n_clr j)) (Finset.mem_univ i))
        have hdm : 1 ≤ d - m.1 := Nat.sub_pos_of_lt m.2
        exact h1.trans (Nat.le_mul_of_pos_left N hdm)
      have hpow_add : (d - m.1) * N - n_clr i m + n_clr i m + m.1 * N = d * N := by
        rw [Nat.sub_add_cancel hnle, ← add_mul, Nat.sub_add_cancel m.2.le]
      change 𝒳.germToFunctionField (U i) ((f i) ^ ((d - m.1) * N - n_clr i m) * a_clr i m) *
          (gf ^ N * h) ^ (m : ℕ) = _
      rw [map_mul, map_pow, mul_pow, ← pow_mul, ← ha_clr i m]
      change gf ^ ((d - m.1) * N - n_clr i m) *
          (gf ^ n_clr i m * 𝒳.germToFunctionField (U 0) (P.coeff m.1)) *
          (gf ^ (N * m.1) * h ^ (m : ℕ)) = _
      rw [show N * m.1 = m.1 * N from mul_comm N m.1]
      calc gf ^ ((d - m.1) * N - n_clr i m) *
            (gf ^ n_clr i m * 𝒳.germToFunctionField (U 0) (P.coeff m.1)) *
            (gf ^ (m.1 * N) * h ^ (m : ℕ))
          = (gf ^ ((d - m.1) * N - n_clr i m) * gf ^ n_clr i m * gf ^ (m.1 * N)) *
              (𝒳.germToFunctionField (U 0) (P.coeff m.1) * h ^ (m : ℕ)) := by ring
        _ = gf ^ ((d - m.1) * N - n_clr i m + n_clr i m + m.1 * N) *
              (𝒳.germToFunctionField (U 0) (P.coeff m.1) * h ^ (m : ℕ)) := by
            rw [← pow_add, ← pow_add]
        _ = _ := by rw [hpow_add]
    calc (h_loc i) ^ d + ∑ m : Fin d,
          (Polynomial.eval₂RingHom (𝒳.germToFunctionField (U i)).hom (h_loc i))
            (Polynomial.C (b m) * Polynomial.X ^ (m : ℕ))
        = gf ^ (d * N) * h ^ d + ∑ m : Fin d,
            gf ^ (d * N) * (𝒳.germToFunctionField (U 0) (P.coeff m.1) * h ^ (m : ℕ)) := by
          rw [Finset.sum_congr rfl (fun m _ ↦ hterm m)]
          dsimp only [h_loc, gf]
          rw [mul_pow, ← pow_mul, mul_comm N d]
      _ = gf ^ (d * N) *
            (h ^ d + ∑ m : Fin d, 𝒳.germToFunctionField (U 0) (P.coeff m.1) * h ^ (m : ℕ)) := by
          rw [← Finset.mul_sum, ← mul_add]
      _ = 0 := by rw [hsum_P, mul_zero]
  have h_compat : ∀ (i k : Fin (r + 1)) (y : 𝒳), y ∈ U i → y ∈ U k →
      ∃ u : (𝒳.presheaf.stalk y)ˣ,
        h_loc i = algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u.1 * h_loc k := by
    intro i k y hyi hyk
    let V := U i ⊓ U k
    obtain ⟨v, hv⟩ := unit_ratio_of_nonvanishing E (s k) (s i) V inf_le_right inf_le_left
    have hV_le_k : V ≤ E.obj.nonvanishingLocus (E.obj.presheaf.map V.leTop.op (s k)) := by
      rw [Scheme.Modules.nonvanishingLocus_map]; exact le_inf le_rfl inf_le_right
    have hres_eq : 𝒳.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op (f i) * v.1 =
        𝒳.presheaf.map (homOfLE (inf_le_right : V ≤ U k)).op (f k) := by
      refine Scheme.Modules.injective_smul_of_le_nonvanishingLocus hV_le_k ?_
      dsimp only
      have h1 : (𝒳.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op (f i) * v.1) •
            E.obj.presheaf.map V.leTop.op (s k) =
          𝒳.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op (f i) •
            E.obj.presheaf.map V.leTop.op (s i) := by
        rw [mul_smul, hv]
      have hres_si : E.obj.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op
            (E.obj.presheaf.map (U i).leTop.op (s i)) =
          E.obj.presheaf.map V.leTop.op (s i) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
      have hres_sk : E.obj.presheaf.map (homOfLE (inf_le_right : V ≤ U k)).op
            (E.obj.presheaf.map (U k).leTop.op (s k)) =
          E.obj.presheaf.map V.leTop.op (s k) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
      have hres_s0i : E.obj.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op
            (E.obj.presheaf.map (U i).leTop.op (s 0)) =
          E.obj.presheaf.map V.leTop.op (s 0) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
      have hres_s0k : E.obj.presheaf.map (homOfLE (inf_le_right : V ≤ U k)).op
            (E.obj.presheaf.map (U k).leTop.op (s 0)) =
          E.obj.presheaf.map V.leTop.op (s 0) := by
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]; rfl
      have h2 : 𝒳.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op (f i) •
            E.obj.presheaf.map V.leTop.op (s i) =
          E.obj.presheaf.map V.leTop.op (s 0) := by
        have hmap := congrArg (E.obj.presheaf.map (homOfLE (inf_le_left : V ≤ U i)).op) (hf i)
        rw [Scheme.Modules.map_smul, hres_si, hres_s0i] at hmap
        exact hmap
      have h3 : 𝒳.presheaf.map (homOfLE (inf_le_right : V ≤ U k)).op (f k) •
            E.obj.presheaf.map V.leTop.op (s k) =
          E.obj.presheaf.map V.leTop.op (s 0) := by
        have hmap := congrArg (E.obj.presheaf.map (homOfLE (inf_le_right : V ≤ U k)).op) (hf k)
        rw [Scheme.Modules.map_smul, hres_sk, hres_s0k] at hmap
        exact hmap
      exact h1.trans (h2.trans h3.symm)
    have hyV : y ∈ V := ⟨hyi, hyk⟩
    have hgerm_eq := congrArg (𝒳.presheaf.germ V y hyV) hres_eq
    rw [map_mul, TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hgerm_eq
    let u₀ : (𝒳.presheaf.stalk y)ˣ := Units.map (𝒳.presheaf.germ V y hyV).hom v
    let u : (𝒳.presheaf.stalk y)ˣ := u₀⁻¹ ^ N
    refine ⟨u, ?_⟩
    have halg := congrArg (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField) hgerm_eq
    rw [map_mul, Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hyi (f i),
      Scheme.algebraMap_germ_eq_germToFunctionField (X := 𝒳) hyk (f k)] at halg
    have hu₀_val : (u₀ : 𝒳.presheaf.stalk y) = 𝒳.presheaf.germ V y hyV v.1 := rfl
    have hpow_alg : 𝒳.germToFunctionField (U i) (f i) ^ N *
          (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u₀.1) ^ N =
        𝒳.germToFunctionField (U k) (f k) ^ N := by
      rw [← mul_pow]
      exact congrArg (· ^ N) (by rw [hu₀_val]; exact halg)
    have hinv_alg :
        algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField
            (u₀⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 *
          algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u₀.1 = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    have hu_eq : 𝒳.germToFunctionField (U i) (f i) ^ N =
        algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u.1 *
          𝒳.germToFunctionField (U k) (f k) ^ N := by
      have hu_val : u.1 = (u₀⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 ^ N := Units.val_pow_eq_pow_val u₀⁻¹ N
      rw [hu_val, map_pow, ← hpow_alg]
      calc 𝒳.germToFunctionField (U i) (f i) ^ N
          = 𝒳.germToFunctionField (U i) (f i) ^ N * 1 ^ N := by simp
        _ = 𝒳.germToFunctionField (U i) (f i) ^ N *
              (algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField (u₀⁻¹ : (𝒳.presheaf.stalk y)ˣ).1 *
                algebraMap (𝒳.presheaf.stalk y) 𝒳.functionField u₀.1) ^ N := by rw [hinv_alg]
        _ = _ := by rw [mul_pow]; ring
    dsimp only [h_loc]
    rw [hu_eq, mul_assoc]
  obtain ⟨𝒳', hInt', π, hFinπ, hIso_pb, hstalk⟩ :=
    exists_adjoin_glued_cover j U hs_aff hs_ne hs_cov h_loc hh_int h_compat hh_loc0 hη0
  let _ : 𝒳'.Over (Spec (.of (NormedField.valuationSubring K))) :=
    ⟨π ≫ (𝒳 ↘ Spec (.of (NormedField.valuationSubring K)))⟩
  have _ : IsIso (pullback.snd π j) := hIso_pb
  let j' : X ⟶ 𝒳' := inv (pullback.snd π j) ≫ pullback.fst π j
  have hj'π : j' ≫ π = j := by
    dsimp only [j']
    rw [Category.assoc, pullback.condition, IsIso.inv_hom_id_assoc]
  have _ : IsOpenImmersion j' := by dsimp only [j']; infer_instance
  have _ : IsDominant j := isDominant_of_openImm _
  have _ : IsDominant j' := isDominant_of_openImm _
  have _ : IsDominant (j' ≫ π) := hj'π ▸ inferInstance
  have hDomπ : IsDominant π := isDominant_of_comp j' π
  have _ : IsIso j.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j
  have _ : IsIso j'.functionFieldMap := isIso_functionFieldMap_of_isOpenImmersion j'
  have hIso_ff : IsIso π.functionFieldMap := by
    have hcong : ∀ {f g : X ⟶ 𝒳} [IsDominant f] [IsDominant g],
        f = g → f.functionFieldMap = g.functionFieldMap := by
      rintro f g _ _ rfl; rfl
    have heq : π.functionFieldMap ≫ j'.functionFieldMap = j.functionFieldMap :=
      (Scheme.Hom.functionFieldMap_comp j' π).symm.trans (hcong hj'π)
    have hcomp : IsIso (π.functionFieldMap ≫ j'.functionFieldMap) := heq ▸ inferInstance
    exact IsIso.of_isIso_comp_right π.functionFieldMap j'.functionFieldMap
  have hpb_j' : IsPullback j' (X ↘ Spec (.of K))
      (𝒳' ↘ Spec (.of (NormedField.valuationSubring K)))
      (NormedField.specValuationSubringMap K) := by
    have hpb1 : IsPullback (pullback.fst π j) (pullback.snd π j) π j :=
      IsPullback.of_hasPullback π j
    have hpb2 := hpb1.paste_vert h𝒳.isPullback
    exact hpb2.of_iso (asIso (pullback.snd π j)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp [j']) (by simp) (by simp; rfl) (by simp)
  have hProp' : IsProper (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) := by
    have _ : IsProper π := inferInstance
    have _ : IsProper (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) := h𝒳.isProper_model
    exact MorphismProperty.comp_mem @IsProper π
      (𝒳 ↘ Spec (.of (NormedField.valuationSubring K))) inferInstance inferInstance
  have hFlat' : Flat (𝒳' ↘ Spec (.of (NormedField.valuationSubring K))) :=
    flat_of_isIntegral_over_valuationSubring K j' hpb_j'.w
  have h𝒳' : IsProperFlatModelOver K X 𝒳' j' :=
    (isProperFlatModelOver_iff K X 𝒳' j').mpr ⟨hProp', hFlat', hpb_j'⟩
  let A' : InvertibleSheaf 𝒳' := (InvertibleSheaf.pullback π).obj A
  have hA' : (LineBundleClass.mk A').IsAmple := by
    change (LineBundleClass.mk ((InvertibleSheaf.pullback π).obj A)).IsAmple
    rw [← LineBundleClass.pullback_mk]
    exact hA.pullback_of_isFinite π
  exact ⟨𝒳', inferInstance, hInt', π, hDomπ, j', h𝒳', A', hFinπ, hIso_ff, rfl, hj'π, hA',
    fun η' hη' ↦ hstalk hη'⟩

end FiniteBirationalAdjoin

end AlgebraicGeometry.CurveBranchCover
