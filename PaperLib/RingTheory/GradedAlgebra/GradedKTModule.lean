module

public import PaperLib.LinearAlgebra.Graded.JordanDegreeType
public import PaperLib.RingTheory.StanleyReisner.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.DirectSum.Internal
public import TauCeti.LinearAlgebra.Graded.ExtendByZero
public import TauCeti.LinearAlgebra.Graded.Shift
public import TauCeti.LinearAlgebra.PiTensorProduct.SlotSum
public import TauCeti.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import PaperLib.RingTheory.GradedAlgebra.WeakLefschetz
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Nilpotent.Basic
import TauCeti.LinearAlgebra.End.TensorProduct
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Graded `k[T]`-Modules, Cyclic Shift Modules, and Leibniz Tensor Products

Graded Jordan-type theory for nilpotent graded `k[T]`-modules, cyclic modules `δ_r(-j)`,
Leibniz tensor products, and monomial complete intersections following Han and Monsky (1993):

1. **Graded Jordan-type theorems (`Module.End`)**: `jordanDegreeType_sum_of_isInternal`,
   `jordanDegreeType_directSum`, `exists_mem_not_mem_range_of_mem_jordanDegreeType`, and
   `mem_jordanDegreeType_pow_of_mul` (`_int`, `_nat`).
2. **Graded `k[T]`-modules (`GradedAlgebra`)**: `GradedKTModule`, `jordanDegreeType_eq_of_chain`,
   `Equiv`, `shift`, `deltaModule`, `deltaEquivPolynomialQuotient`, `tensor`, `piTensor`,
   `monomialCI`, `monomialCIEquivPiTensor`, and `monomialCI_jordanDegreeType_eq_piTensor`.
-/

public section

open Module Submodule Finset
open scoped DirectSum TensorProduct

/-! ### Part 1: Graded Jordan-Type Structural Theorems -/

namespace Module.End

section StructuralLemmas

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {γ : Type*} [DecidableEq γ] [AddCancelCommMonoid γ]

/-- Independence of `jordanDegreeType` from the choice of `DirectSum.Decomposition` instance on
the same submodule family `𝒜`. -/
theorem jordanDegreeType_congr_decomposition (𝒜 : γ → Submodule K V)
    (i₁ i₂ : DirectSum.Decomposition 𝒜) {d : γ} {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f) :
    @jordanDegreeType K V _ _ _ _ γ _ _ 𝒜 i₁ d f hf_hom hf_nil =
      @jordanDegreeType K V _ _ _ _ γ _ _ 𝒜 i₂ d f hf_hom hf_nil := by
  have ⟨ι, _, c, deg, hc⟩ :=
    @exists_homogeneous_jordanChainBasis K V _ _ _ _ γ _ _ 𝒜 i₁ d f hf_hom hf_nil
  exact (@JordanChainBasis.jordanDegreeType_eq K V _ _ _ _ γ _ _ 𝒜 i₁ d f ι _ c deg hc
    hf_hom hf_nil).trans (@JordanChainBasis.jordanDegreeType_eq K V _ _ _ _ γ _ _ 𝒜 i₂ d f ι _
      c deg hc hf_hom hf_nil).symm

/-- Restricting a graded internal decomposition to a component-stable submodule `W` produces an
internal direct-sum decomposition of `W`. -/
theorem isInternal_comap_subtype {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {δ : Type*} [DecidableEq δ] (ℳ : δ → Submodule R M) [DirectSum.Decomposition ℳ]
    (W : Submodule R M) (hW : ∀ x ∈ W, ∀ g : δ, (DirectSum.decompose ℳ x g : M) ∈ W) :
    DirectSum.IsInternal (fun g ↦ (ℳ g).comap W.subtype) := by
  refine TauCeti.DirectSum.isInternal_comap ℳ (fun g ↦ (ℳ g).comap W.subtype)
    W.subtype W.injective_subtype (fun _ _ ↦ Iff.rfl) fun g x ↦ ?_
  rw [Submodule.range_subtype]; exact hW x.1 x.2 g

/-- Canonical `DirectSum.Decomposition` on a component-stable submodule `W`. -/
@[instance_reducible]
noncomputable def decompositionComapSubtype {R M : Type*} [Semiring R] [AddCommMonoid M]
    [Module R M] {δ : Type*} [DecidableEq δ] (ℳ : δ → Submodule R M) [DirectSum.Decomposition ℳ]
    (W : Submodule R M) (hW : ∀ x ∈ W, ∀ g : δ, (DirectSum.decompose ℳ x g : M) ∈ W) :
    DirectSum.Decomposition (fun g ↦ (ℳ g).comap W.subtype) :=
  (isInternal_comap_subtype ℳ W hW).chooseDecomposition

/-- Restricting a homogeneous endomorphism to an invariant submodule preserves homogeneity on the
pulled-back grading. -/
theorem isHomogeneous_restrict {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {δ : Type*} [AddMonoid δ] {ℳ : δ → Submodule R M} {q : δ} {T : Module.End R M}
    (hT : TauCeti.LinearMap.IsHomogeneous T ℳ ℳ q) {W : Submodule R M}
    (hW : ∀ x ∈ W, T x ∈ W) :
    TauCeti.LinearMap.IsHomogeneous (T.restrict hW)
      (fun g ↦ (ℳ g).comap W.subtype) (fun g ↦ (ℳ g).comap W.subtype) q :=
  TauCeti.LinearMap.isHomogeneous_def.mpr fun _ _ hx ↦ hT.map_mem hx

private theorem restrict_pow_coe {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : Module.End R M} {W : Submodule R M} (hW : ∀ x ∈ W, T x ∈ W) (k : ℕ) (x : W) :
    (((T.restrict hW) ^ k) x : M) = (T ^ k) (x : M) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ', mul_apply_eq_comp, LinearMap.restrict_apply, ih]

/-- Restricting a nilpotent endomorphism to an invariant submodule preserves nilpotency. -/
theorem isNilpotent_restrict {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {T : Module.End R M} (hT : IsNilpotent T) {W : Submodule R M}
    (hW : ∀ x ∈ W, T x ∈ W) : IsNilpotent (T.restrict hW) :=
  let ⟨m, hm⟩ := hT
  ⟨m, LinearMap.ext fun x ↦ Subtype.ext (by rw [restrict_pow_coe, hm]; rfl)⟩

/-- **Direct-sum additivity of `jordanDegreeType` (internal decomposition)**: if `V` decomposes
internally as `⨁ i : κ, W i` where each `W i` is `f`-invariant and stable under the homogeneous
projections of `𝒜`, then `jordanDegreeType` of `(V, 𝒜, f)` equals the sum over `i`. -/
theorem jordanDegreeType_sum_of_isInternal {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
    {d : γ} {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f)
    {κ : Type*} [Fintype κ] [DecidableEq κ] (W : κ → Submodule K V)
    (hW_int : DirectSum.IsInternal W)
    (hW_inv : ∀ i x, x ∈ W i → f x ∈ W i)
    (hW_hom : ∀ i x, x ∈ W i → ∀ g, (DirectSum.decompose 𝒜 x g : V) ∈ W i) :
    let 𝒜W : ∀ i : κ, γ → Submodule K (W i) := fun i g ↦ (𝒜 g).comap (W i).subtype
    let _ : ∀ i : κ, DirectSum.Decomposition (𝒜W i) := fun i ↦
      decompositionComapSubtype 𝒜 (W i) (hW_hom i)
    jordanDegreeType 𝒜 f hf_hom hf_nil =
      ∑ i : κ, jordanDegreeType (𝒜W i) (f.restrict (hW_inv i))
        (isHomogeneous_restrict (ℳ := 𝒜) hf_hom (hW_inv i))
        (isNilpotent_restrict hf_nil (hW_inv i)) := by
  classical
  intro 𝒜W instW
  have hbas : ∀ i : κ, ∃ (ι : Type) (_ : Fintype ι)
      (c : Module.End.JordanChainBasis (f.restrict (hW_inv i)) ι) (deg : ι → γ),
      c.IsHomogeneous (𝒜W i) deg := fun i ↦
    exists_homogeneous_jordanChainBasis (𝒜 := 𝒜W i)
      (isHomogeneous_restrict (ℳ := 𝒜) hf_hom (hW_inv i))
      (isNilpotent_restrict hf_nil (hW_inv i))
  choose ι_i instFin c_i deg_i hc_i using hbas
  let ιAll := Σ i : κ, ι_i i
  let lenAll : ιAll → ℕ := fun p ↦ (c_i p.1).len p.2
  let headAll : ιAll → V := fun p ↦ ((c_i p.1).head p.2 : V)
  have hpow_coe : ∀ (i : κ) (k : ℕ) (x : W i),
      (f ^ k) (x : V) = (((f.restrict (hW_inv i)) ^ k) x : V) := fun i k x ↦
    (restrict_pow_coe (hW_inv i) k x).symm
  have hli : LinearIndependent K
      (fun p : Σ q : ιAll, Fin (lenAll q) ↦ (f ^ (p.2 : ℕ)) (headAll p.1)) := by
    rw [Fintype.linearIndependent_iff]; intro a ha p₀
    let e : (⨁ i : κ, W i) ≃ₗ[K] V := LinearEquiv.ofBijective (DirectSum.coeLinearMap W) hW_int
    let comp : ∀ i : κ, W i := fun i ↦ ∑ q : ι_i i, ∑ j : Fin ((c_i i).len q),
      a ⟨⟨i, q⟩, j⟩ • (((f.restrict (hW_inv i)) ^ (j : ℕ)) ((c_i i).head q))
    let x : ⨁ i : κ, W i := ∑ i : κ, DirectSum.of (fun i ↦ W i) i (comp i)
    have hx_val : e x =
        ∑ p : Σ q : ιAll, Fin (lenAll q), a p • (f ^ (p.2 : ℕ)) (headAll p.1) := by
      change DirectSum.coeLinearMap W x = _; dsimp only [x]; rw [map_sum]
      conv_rhs => rw [Fintype.sum_sigma, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [DirectSum.coeLinearMap_of]
      simp only [comp, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
      exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hpow_coe]
    have hx0 : x = 0 := e.injective (hx_val.trans (ha.trans (map_zero e).symm))
    have hcomp : ∑ q : Σ r : ι_i p₀.1.1, Fin ((c_i p₀.1.1).len r),
        a ⟨⟨p₀.1.1, q.1⟩, q.2⟩ •
          (((f.restrict (hW_inv p₀.1.1)) ^ (q.2 : ℕ)) ((c_i p₀.1.1).head q.1)) = 0 := by
      have h0 := congrArg (fun z : ⨁ i : κ, W i ↦ z p₀.1.1) hx0
      rw [Fintype.sum_sigma]
      simpa [x, comp, DirectSum.sum_apply, DirectSum.of_apply] using h0
    simpa using (Fintype.linearIndependent_iff.mp (c_i p₀.1.1).linearIndependent)
      (fun q : Σ r : ι_i p₀.1.1, Fin ((c_i p₀.1.1).len r) ↦ a ⟨⟨p₀.1.1, q.1⟩, q.2⟩)
      hcomp ⟨p₀.1.2, p₀.2⟩
  have hspan : Submodule.span K
      (Set.range fun p : Σ q : ιAll, Fin (lenAll q) ↦ (f ^ (p.2 : ℕ)) (headAll p.1)) = ⊤ := by
    rw [eq_top_iff, ← hW_int.submodule_iSup_eq_top, iSup_le_iff]; intro i x hx
    have hxW : (⟨x, hx⟩ : W i) ∈ Submodule.span K
        (Set.range fun q : Σ r : ι_i i, Fin ((c_i i).len r) ↦
          ((f.restrict (hW_inv i)) ^ (q.2 : ℕ)) ((c_i i).head q.1)) := by
      rw [(c_i i).span_eq_top]; exact Submodule.mem_top
    have hxV := Submodule.mem_map_of_mem (f := (W i).subtype) hxW
    rw [Submodule.map_span, ← Set.range_comp] at hxV
    refine (Submodule.span_mono ?_) hxV
    rintro _ ⟨q, rfl⟩; exact ⟨⟨⟨i, q.1⟩, q.2⟩, by simp [headAll, hpow_coe]⟩
  let cAll : f.JordanChainBasis ιAll :=
    { len := lenAll, head := headAll, len_pos := fun ⟨i, a⟩ ↦ (c_i i).len_pos a
      pow_len_apply_head := fun ⟨i, a⟩ ↦ by
        simp only [lenAll, headAll]; rw [hpow_coe, (c_i i).pow_len_apply_head a]; rfl
      linearIndependent := hli, span_eq_top := hspan }
  have hcAll : cAll.IsHomogeneous 𝒜 (fun p ↦ deg_i p.1 p.2) := fun ⟨i, a⟩ ↦ hc_i i a
  rw [cAll.jordanDegreeType_eq hcAll hf_hom hf_nil, Finset.sum_congr rfl fun i _ ↦
    (c_i i).jordanDegreeType_eq (hc_i i) (isHomogeneous_restrict (ℳ := 𝒜) hf_hom (hW_inv i))
      (isNilpotent_restrict hf_nil (hW_inv i))]
  ext ⟨r, g⟩; rw [cAll.count_degreeType]
  have hsum_count : ∀ s : Finset κ, (∑ i ∈ s, (c_i i).degreeType (deg_i i)).count (r, g) =
      ∑ i ∈ s, ((c_i i).degreeType (deg_i i)).count (r, g) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => simp [Finset.sum_insert ha, Multiset.count_add, ih]
  rw [hsum_count]; simp_rw [JordanChainBasis.count_degreeType, Finset.card_filter]
  rw [Fintype.sum_sigma]

/-- **Direct-sum additivity of `jordanDegreeType` (graded equivalence to an external direct sum)**:
if `e : V ≃ₗ[K] ⨁ i : κ, V_i` carries each `𝒜 g` into the degree-`g` summands of `𝒜_i` and
intertwines `f` with `f_i`, then `jordanDegreeType` decomposes as the sum over `i : κ`. -/
theorem jordanDegreeType_directSum {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
    {d : γ} {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f)
    {κ : Type*} [Fintype κ]
    (V_i : κ → Type*) [∀ i, AddCommGroup (V_i i)] [∀ i, Module K (V_i i)]
    [∀ i, FiniteDimensional K (V_i i)]
    (𝒜_i : ∀ i, γ → Submodule K (V_i i)) [∀ i, DirectSum.Decomposition (𝒜_i i)]
    (f_i : ∀ i, End K (V_i i))
    (hf_i_hom : ∀ i, TauCeti.LinearMap.IsHomogeneous (f_i i) (𝒜_i i) (𝒜_i i) d)
    (hf_i_nil : ∀ i, IsNilpotent (f_i i))
    (e : V ≃ₗ[K] ⨁ i : κ, V_i i)
    (he_hom : ∀ g x, x ∈ 𝒜 g → ∀ i, e x i ∈ 𝒜_i i g)
    (he_inter : ∀ x i, e (f x) i = f_i i (e x i)) :
    jordanDegreeType 𝒜 f hf_hom hf_nil =
      ∑ i : κ, jordanDegreeType (𝒜_i i) (f_i i) (hf_i_hom i) (hf_i_nil i) := by
  classical
  let W : κ → Submodule K V := fun i ↦ (DirectSum.summand K V_i i).comap e.toLinearMap
  have hW_int : DirectSum.IsInternal W := by
    have hmap : W = fun i ↦ (DirectSum.summand K V_i i).map e.symm.toLinearMap := by
      funext i; ext x; simp [W, Submodule.mem_map_equiv]
    rw [hmap]; exact (DirectSum.isInternal_summand (R := K) (M := V_i)).map_linearEquiv e.symm
  have hW_mem : ∀ i x, x ∈ W i ↔ ∃ m : V_i i, e x = DirectSum.of V_i i m := fun i x ↦ by
    simp [W, DirectSum.mem_summand, eq_comm]
  have hW_inv : ∀ i x, x ∈ W i → f x ∈ W i := fun i x hx ↦ by
    obtain ⟨m, hm⟩ := (hW_mem i x).mp hx
    refine (hW_mem i (f x)).mpr ⟨f_i i m, DirectSum.ext fun j ↦ ?_⟩
    rw [he_inter, hm]
    by_cases hij : j = i
    · subst hij; simp
    · simp [DirectSum.of_eq_of_ne _ _ _ hij]
  have hproj : ∀ (j : κ) (g : γ) (x : V),
      e (DirectSum.decompose 𝒜 x g : V) j = (DirectSum.decompose (𝒜_i j) (e x j) g : V_i j) :=
    fun j g x ↦ DirectSum.map_decompose_shift 𝒜 (𝒜_i j)
      { toFun := fun z ↦ e z j, map_zero' := by simp, map_add' := fun _ _ ↦ by simp }
      id Function.injective_id (fun h z hz ↦ he_hom h z hz j) g x
  have hW_hom : ∀ i x, x ∈ W i → ∀ g, (DirectSum.decompose 𝒜 x g : V) ∈ W i := fun i x hx g ↦ by
    obtain ⟨m, hm⟩ := (hW_mem i x).mp hx
    refine (hW_mem i _).mpr ⟨(e (DirectSum.decompose 𝒜 x g : V)) i, DirectSum.ext fun j ↦ ?_⟩
    by_cases hij : j = i
    · subst hij; simp
    · rw [DirectSum.of_eq_of_ne _ _ _ hij, hproj j g x, hm, DirectSum.of_eq_of_ne _ _ _ hij]; simp
  rw [jordanDegreeType_sum_of_isInternal hf_hom hf_nil W hW_int hW_inv hW_hom]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have instW : DirectSum.Decomposition (fun g ↦ (𝒜 g).comap (W i).subtype) :=
    decompositionComapSubtype 𝒜 (W i) (hW_hom i)
  let e_i : W i ≃ₗ[K] V_i i :=
    { toFun := fun x ↦ e x.1 i, map_add' := fun _ _ ↦ by simp
      map_smul' := fun r x ↦ by simp [DirectSum.smul_apply]
      invFun := fun m ↦ ⟨e.symm (DirectSum.lof K κ V_i i m),
        (hW_mem i _).mpr ⟨m, by simp [DirectSum.lof_eq_of]⟩⟩
      left_inv := fun x ↦ Subtype.ext <| e.injective <| by
        obtain ⟨m, hm⟩ := (hW_mem i x.1).mp x.2; simp [hm, DirectSum.lof_eq_of]
      right_inv := fun m ↦ by simp [DirectSum.lof_eq_of] }
  have he_i_grading : ∀ g, ((𝒜 g).comap (W i).subtype).map e_i.toLinearMap = 𝒜_i i g := fun g ↦ by
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩; exact he_hom g x.1 hx i
    · intro m hm; let y := e.symm (DirectSum.lof K κ V_i i m)
      have hdecomp : (DirectSum.decompose 𝒜 y g : V) = y := by
        apply e.injective; refine DirectSum.ext fun j ↦ ?_
        rw [hproj j g y]; simp only [y, e.apply_symm_apply]
        by_cases hij : j = i
        · subst hij; simpa using DirectSum.decompose_of_mem_same (𝒜_i j) (by simpa using hm)
        · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ hij]
      exact ⟨⟨y, (hW_mem i _).mpr ⟨m, by simp [y, DirectSum.lof_eq_of]⟩⟩,
        hdecomp ▸ (DirectSum.decompose 𝒜 y g).2, by simp [e_i, y]⟩
  rw [jordanDegreeType_congr_decomposition _ (decompositionComapSubtype 𝒜 (W i) (hW_hom i)) instW]
  exact (jordanDegreeType_eq_of_graded_equiv e_i he_i_grading
    (isHomogeneous_restrict (ℳ := 𝒜) hf_hom (hW_inv i)) (isNilpotent_restrict hf_nil (hW_inv i))
    (hf_i_hom i) (hf_i_nil i) fun x ↦ by simp [e_i, he_inter]).symm

/-- **Cyclic summand and head non-membership in `range f`**: every pair `(r, g)` in
`jordanDegreeType 𝒜 f hf_hom hf_nil` satisfies `1 ≤ r` and is witnessed by a homogeneous chain
head `v ∈ 𝒜 g` not lying in `LinearMap.range f` with `(f ^ (r - 1)) v ≠ 0` and `(f ^ r) v = 0`. -/
theorem exists_mem_not_mem_range_of_mem_jordanDegreeType
    {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜] {d : γ} {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f)
    {r : ℕ} {g : γ} (hrg : (r, g) ∈ jordanDegreeType 𝒜 f hf_hom hf_nil) :
    1 ≤ r ∧ ∃ v ∈ 𝒜 g, v ∉ LinearMap.range f ∧ (f ^ (r - 1)) v ≠ 0 ∧ (f ^ r) v = 0 := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.mem_degreeType] at hrg
  obtain ⟨i, hi⟩ := hrg; obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hi
  refine ⟨c.len_pos i, c.head i, hc i, ?_, ?_, c.pow_len_apply_head i⟩
  · rintro ⟨w, hw⟩
    have h0 := LinearMap.congr_fun
      (c.basis_coord_comp_pow_eq_zero (p := ⟨i, ⟨0, c.len_pos i⟩⟩) (k := 1) (by simp)) w
    have h1 : c.basis.coord ⟨i, ⟨0, c.len_pos i⟩⟩ (c.head i) = 1 := by
      rw [show c.head i = c.basis ⟨i, ⟨0, c.len_pos i⟩⟩ by simp [c.basis_apply],
        Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [LinearMap.comp_apply, pow_one, hw, h1] at h0; exact one_ne_zero h0
  · rw [show (f ^ (c.len i - 1)) (c.head i) = c.basis ⟨i, ⟨c.len i - 1,
      by have := c.len_pos i; omega⟩⟩ by rw [c.basis_apply]]
    exact c.basis.ne_zero _

/-- Homogeneity of `T ^ m` when `T` is homogeneous of degree `q`. -/
theorem isHomogeneous_pow_of_isHomogeneous {k M : Type*} [Semiring k] [AddCommMonoid M]
    [Module k M] {δ : Type*} [AddMonoid δ] {ℳ : δ → Submodule k M} {q : δ} {T : End k M}
    (hT : TauCeti.LinearMap.IsHomogeneous T ℳ ℳ q) (m : ℕ) :
    TauCeti.LinearMap.IsHomogeneous (T ^ m) ℳ ℳ (m • q) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_nsmul, Module.End.one_eq_id]; exact TauCeti.LinearMap.isHomogeneous_id ℳ
  | succ m ih => rw [pow_succ', mul_eq_comp, succ_nsmul]; exact hT.comp ih

/-- Nilpotency of `x ^ q` for `1 ≤ q` when `x` is nilpotent. -/
theorem isNilpotent_pow_of_isNilpotent {R : Type*} [MonoidWithZero R] {x : R}
    (hx : IsNilpotent x) {q : ℕ} (hq : 1 ≤ q) : IsNilpotent (x ^ q) := by
  obtain ⟨m, hm⟩ := hx
  cases m with
  | zero => exact ⟨0, by simpa using hm⟩
  | succ m => exact ⟨m + 1, by rw [← pow_mul, mul_comm q, pow_mul, hm, zero_pow (by omega)]⟩

private theorem jordanDegreeType_congr_deg {𝒜 : γ → Submodule K V}
    [DirectSum.Decomposition 𝒜] {d₁ d₂ : γ} (hd : d₁ = d₂) {f : End K V}
    (hf₁ : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d₁) (hf_nil : IsNilpotent f)
    (hf₂ : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d₂ := hd ▸ hf₁) :
    jordanDegreeType 𝒜 f hf₁ hf_nil = jordanDegreeType 𝒜 f hf₂ hf_nil := by
  subst hd; rfl

/-- **Power splitting of `jordanDegreeType`**: if `(q * lam, g) ∈ jordanDegreeType 𝒜 f` with
`1 ≤ q` and `1 ≤ lam`, then `(lam, g) ∈ jordanDegreeType 𝒜 (f ^ q)`. -/
theorem mem_jordanDegreeType_pow_of_mul {𝒜 : γ → Submodule K V} [DirectSum.Decomposition 𝒜]
    {d : γ} {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 d) (hf_nil : IsNilpotent f)
    {q lam : ℕ} (hq : 1 ≤ q) (hlam : 1 ≤ lam) {g : γ}
    (hmem : (q * lam, g) ∈ jordanDegreeType 𝒜 f hf_hom hf_nil)
    (hfq_hom : TauCeti.LinearMap.IsHomogeneous (f ^ q) 𝒜 𝒜 (q • d) :=
      isHomogeneous_pow_of_isHomogeneous hf_hom q)
    (hfq_nil : IsNilpotent (f ^ q) := isNilpotent_pow_of_isNilpotent hf_nil hq) :
    (lam, g) ∈ jordanDegreeType 𝒜 (f ^ q) hfq_hom hfq_nil := by
  obtain ⟨ι, _, c, deg, hc⟩ := exists_homogeneous_jordanChainBasis (𝒜 := 𝒜) hf_hom hf_nil
  rw [c.jordanDegreeType_eq hc hf_hom hf_nil, c.mem_degreeType] at hmem
  obtain ⟨i₀, hi₀⟩ := hmem; obtain ⟨hi₀_len, hi₀_deg⟩ := Prod.ext_iff.mp hi₀
  dsimp only at hi₀_len hi₀_deg
  let ι' := Σ i : ι, Fin (min q (c.len i))
  let len' : ι' → ℕ := fun ⟨i, a⟩ ↦ (c.len i - 1 - a) / q + 1
  let head' : ι' → V := fun ⟨i, a⟩ ↦ (f ^ (a : ℕ)) (c.head i)
  have hpow_ge : ∀ (i : ι) (a : Fin (min q (c.len i))),
      c.len i ≤ q * ((c.len i - 1 - a) / q + 1) + a := fun i a ↦ by
    have := lt_of_lt_of_le a.isLt (min_le_left _ _)
    have := lt_of_lt_of_le a.isLt (min_le_right _ _)
    have hlt := Nat.lt_div_mul_add (a := c.len i - 1 - a) (b := q) (by omega)
    rw [mul_add, mul_one, mul_comm ((c.len i - 1 - a) / q) q] at *; omega
  have hfin_heq : ∀ {m n : ℕ} (h : m = n) (x : Fin m) (y : Fin n), (x : ℕ) = (y : ℕ) → HEq x y := by
    rintro m _ rfl x y hxy; exact heq_of_eq (Fin.ext hxy)
  let σ : (Σ p : ι', Fin (len' p)) ≃ (Σ i : ι, Fin (c.len i)) :=
    { toFun := fun ⟨⟨i, a⟩, s⟩ ↦ ⟨i, ⟨(a : ℕ) + q * (s : ℕ), by
        have := lt_of_lt_of_le a.isLt (min_le_right _ _)
        have := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp s.isLt)
        have := Nat.mul_div_le (c.len i - 1 - a) q; omega⟩⟩
      invFun := fun ⟨i, j⟩ ↦
        ⟨⟨i, ⟨(j : ℕ) % q,
          lt_min (Nat.mod_lt _ (by omega)) (lt_of_le_of_lt (Nat.mod_le _ _) j.isLt)⟩⟩,
        ⟨(j : ℕ) / q, by
          have hdiv := Nat.div_add_mod (j : ℕ) q; have hj := j.isLt
          have hq_le : q * ((j : ℕ) / q) ≤ c.len i - 1 - (j : ℕ) % q := by omega
          exact Nat.lt_succ_iff.mpr ((Nat.le_div_iff_mul_le (by omega)).mpr
            (by dsimp only; rw [mul_comm]; exact hq_le))⟩⟩
      left_inv := fun ⟨⟨i, a⟩, s⟩ ↦ by
        have ha := lt_of_lt_of_le a.isLt (min_le_left _ _)
        have hm : ((a : ℕ) + q * (s : ℕ)) % q = (a : ℕ) := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
        have hd : ((a : ℕ) + q * (s : ℕ)) / q = (s : ℕ) := by
          rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]
        have hlt_len : (a : ℕ) + q * (s : ℕ) < c.len i := by
          have := lt_of_lt_of_le a.isLt (min_le_right _ _)
          have := Nat.mul_le_mul_left q (Nat.lt_succ_iff.mp s.isLt)
          have := Nat.mul_div_le (c.len i - 1 - a) q; omega
        have hidx : (⟨i, ⟨((a : ℕ) + q * (s : ℕ)) % q,
            lt_min (Nat.mod_lt _ (by omega)) (lt_of_le_of_lt (Nat.mod_le _ _) hlt_len)⟩⟩ : ι') =
            ⟨i, a⟩ := Sigma.ext rfl (heq_of_eq (Fin.ext hm))
        exact Sigma.ext hidx (hfin_heq (congrArg len' hidx) _ _ hd)
      right_inv := fun ⟨i, j⟩ ↦
        Sigma.ext rfl (heq_of_eq (Fin.ext (by dsimp only; rw [Nat.mod_add_div]))) }
  have hfn : (fun p : Σ q' : ι', Fin (len' q') ↦ ((f ^ q) ^ (p.2 : ℕ)) (head' p.1)) =
      c.basis ∘ σ := by
    funext ⟨⟨i, a⟩, s⟩
    change ((f ^ q) ^ (s : ℕ)) ((f ^ (a : ℕ)) (c.head i)) = c.basis (σ ⟨⟨i, a⟩, s⟩)
    rw [c.basis_apply]
    simp only [σ, Equiv.coe_fn_mk, ← mul_apply_eq_comp, ← pow_mul, ← pow_add,
      add_comm (q * (s : ℕ)) (a : ℕ)]
  let c' : (f ^ q).JordanChainBasis ι' :=
    { len := len', head := head', len_pos := fun _ ↦ Nat.succ_pos _
      pow_len_apply_head := fun ⟨i, a⟩ ↦ by
        simp only [head', len', ← mul_apply_eq_comp, ← pow_mul, ← pow_add]
        exact pow_map_zero_of_le (hpow_ge i a) (c.pow_len_apply_head i)
      linearIndependent := by rw [hfn]; exact c.basis.linearIndependent.comp σ σ.injective
      span_eq_top := by rw [hfn, EquivLike.range_comp]; exact c.basis.span_eq }
  have hc' : c'.IsHomogeneous 𝒜 (fun ⟨i, a⟩ ↦ deg i + (a : ℕ) • d) := fun ⟨i, a⟩ ↦
    (isHomogeneous_pow_of_isHomogeneous hf_hom (a : ℕ)).map_mem (hc i)
  rw [c'.jordanDegreeType_eq hc' hfq_hom hfq_nil, c'.mem_degreeType]
  refine ⟨⟨i₀, ⟨0, lt_min (by omega) (c.len_pos i₀)⟩⟩, Prod.ext ?_ (by simp [hi₀_deg])⟩
  dsimp [c', len']
  have hq_le_mul : q ≤ q * lam := Nat.le_mul_of_pos_right q hlam
  rw [hi₀_len, show q * lam - 1 = q * (lam - 1) + (q - 1) by
      rw [Nat.mul_sub_left_distrib, mul_one]; omega,
    add_comm (q * (lam - 1)) (q - 1), Nat.add_mul_div_left _ _ (by omega),
    Nat.div_eq_of_lt (by omega), zero_add]
  omega

/-- Specialization of `mem_jordanDegreeType_pow_of_mul` to `ℤ`-graded spaces with a degree-`1`
endomorphism `f`. -/
theorem mem_jordanDegreeType_pow_of_mul_int {𝒜 : ℤ → Submodule K V}
    [DirectSum.Decomposition 𝒜] {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 1) (hf_nil : IsNilpotent f)
    {q lam : ℕ} (hq : 1 ≤ q) (hlam : 1 ≤ lam) {j : ℤ}
    (hmem : (q * lam, j) ∈ jordanDegreeType 𝒜 f hf_hom hf_nil)
    (hfq_hom : TauCeti.LinearMap.IsHomogeneous (f ^ q) 𝒜 𝒜 (q : ℤ) :=
      (congrArg (TauCeti.LinearMap.IsHomogeneous (f ^ q) 𝒜 𝒜) (nsmul_one (A := ℤ) q)).mp
        (isHomogeneous_pow_of_isHomogeneous hf_hom q))
    (hfq_nil : IsNilpotent (f ^ q) := isNilpotent_pow_of_isNilpotent hf_nil hq) :
    (lam, j) ∈ jordanDegreeType 𝒜 (f ^ q) hfq_hom hfq_nil := by
  rw [← jordanDegreeType_congr_deg (show q • (1 : ℤ) = (q : ℤ) by simp)
    (isHomogeneous_pow_of_isHomogeneous hf_hom q) hfq_nil hfq_hom]
  exact mem_jordanDegreeType_pow_of_mul hf_hom hf_nil hq hlam hmem

/-- Specialization of `mem_jordanDegreeType_pow_of_mul` to `ℕ`-graded spaces with a degree-`1`
endomorphism `f`. -/
theorem mem_jordanDegreeType_pow_of_mul_nat {𝒜 : ℕ → Submodule K V}
    [DirectSum.Decomposition 𝒜] {f : End K V}
    (hf_hom : TauCeti.LinearMap.IsHomogeneous f 𝒜 𝒜 1) (hf_nil : IsNilpotent f)
    {q lam : ℕ} (hq : 1 ≤ q) (hlam : 1 ≤ lam) {j : ℕ}
    (hmem : (q * lam, j) ∈ jordanDegreeType 𝒜 f hf_hom hf_nil)
    (hfq_hom : TauCeti.LinearMap.IsHomogeneous (f ^ q) 𝒜 𝒜 q :=
      (congrArg (TauCeti.LinearMap.IsHomogeneous (f ^ q) 𝒜 𝒜)
        ((smul_eq_mul (a := q) (b := (1 : ℕ))).trans (mul_one q))).mp
        (isHomogeneous_pow_of_isHomogeneous hf_hom q))
    (hfq_nil : IsNilpotent (f ^ q) := isNilpotent_pow_of_isNilpotent hf_nil hq) :
    (lam, j) ∈ jordanDegreeType 𝒜 (f ^ q) hfq_hom hfq_nil := by
  rw [← jordanDegreeType_congr_deg (show q • (1 : ℕ) = q by simp)
    (isHomogeneous_pow_of_isHomogeneous hf_hom q) hfq_nil hfq_hom]
  exact mem_jordanDegreeType_pow_of_mul hf_hom hf_nil hq hlam hmem

end StructuralLemmas

end Module.End

/-! ### Part 2: Graded `k[T]`-Modules, `δ_r(-j)`, and Leibniz Tensor Products -/

namespace GradedAlgebra

universe u v w z

/-- A finite-dimensional `ℤ`-graded vector space over a field `k` equipped with a nilpotent
homogeneous endomorphism of degree `(d : ℤ)` (a graded nilpotent `k[T]`-module). -/
structure GradedKTModule (k : Type u) [Field k] (d : ℕ) where
  /-- Underlying `k`-vector space. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [finiteDimensional : FiniteDimensional k carrier]
  /-- `ℤ`-indexed grading submodules of `carrier`. -/
  grading : ℤ → Submodule k carrier
  [decomp : DirectSum.Decomposition grading]
  /-- Action of the polynomial indeterminate `T` as a homogeneous nilpotent endomorphism. -/
  op : Module.End k carrier
  isHomogeneous_op : TauCeti.LinearMap.IsHomogeneous op grading grading (d : ℤ)
  isNilpotent_op : IsNilpotent op

attribute [instance] GradedKTModule.addCommGroup GradedKTModule.module
  GradedKTModule.finiteDimensional GradedKTModule.decomp

namespace GradedKTModule

section Basic

variable {k : Type u} [Field k] {d : ℕ}

/-- The Jordan degree type of a graded nilpotent `k[T]`-module. -/
noncomputable def jordanDegreeType (M : GradedKTModule.{u, v} k d) : Multiset (ℕ × ℤ) :=
  Module.End.jordanDegreeType M.grading M.op M.isHomogeneous_op M.isNilpotent_op

/-- Definitional characterization of `GradedKTModule.jordanDegreeType`. -/
theorem jordanDegreeType_def (M : GradedKTModule.{u, v} k d) :
    M.jordanDegreeType =
      Module.End.jordanDegreeType M.grading M.op M.isHomogeneous_op M.isNilpotent_op := by rfl

/-- Every homogeneous Jordan-chain basis of `M` computes `M.jordanDegreeType`. -/
theorem jordanDegreeType_eq_of_chain (M : GradedKTModule.{u, v} k d)
    {ι : Type*} [Fintype ι] (c : M.op.JordanChainBasis ι) (deg : ι → ℤ)
    (hc : c.IsHomogeneous M.grading deg) :
    M.jordanDegreeType = c.degreeType deg :=
  @Module.End.JordanChainBasis.jordanDegreeType_eq k M.carrier _ M.addCommGroup M.module
    M.finiteDimensional ℤ _ _ M.grading M.decomp (d : ℤ) M.op _ _ c deg hc
    M.isHomogeneous_op M.isNilpotent_op

/-- An isomorphism of graded `k[T]`-modules: a `k`-linear equivalence preserving homogeneous
pieces and intertwining the operators. -/
structure Equiv (M : GradedKTModule.{u, v} k d) (N : GradedKTModule.{u, w} k d) where
  /-- Underlying `k`-linear equivalence. -/
  toLinearEquiv : M.carrier ≃ₗ[k] N.carrier
  map_mem_grading : ∀ ⦃g : ℤ⦄ ⦃x : M.carrier⦄, x ∈ M.grading g → toLinearEquiv x ∈ N.grading g
  map_op : ∀ x : M.carrier, toLinearEquiv (M.op x) = N.op (toLinearEquiv x)

namespace Equiv

/-- Reflexivity of `GradedKTModule.Equiv`. -/
def refl (M : GradedKTModule.{u, v} k d) : M.Equiv M where
  toLinearEquiv := LinearEquiv.refl k M.carrier
  map_mem_grading _ _ hx := hx
  map_op _ := rfl

private theorem mem_grading_of_map_mem {M : GradedKTModule.{u, v} k d}
    {N : GradedKTModule.{u, w} k d} (e : M.carrier ≃ₗ[k] N.carrier)
    (he : ∀ ⦃g : ℤ⦄ ⦃x : M.carrier⦄, x ∈ M.grading g → e x ∈ N.grading g)
    {g : ℤ} {y : N.carrier} (hy : y ∈ N.grading g) : e.symm y ∈ M.grading g := by
  have hmap := DirectSum.map_decompose_shift M.grading N.grading e.toLinearMap.toAddMonoidHom
    id Function.injective_id (fun _ _ hx ↦ he hx) g (e.symm y)
  simp only [LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, id_eq,
    LinearEquiv.apply_symm_apply, DirectSum.decompose_of_mem_same N.grading hy] at hmap
  exact (e.injective (hmap.trans (e.apply_symm_apply y).symm)) ▸
    (DirectSum.decompose M.grading (e.symm y) g).2

/-- Symmetry of `GradedKTModule.Equiv`. -/
def symm {M : GradedKTModule.{u, v} k d} {N : GradedKTModule.{u, w} k d}
    (e : M.Equiv N) : N.Equiv M where
  toLinearEquiv := e.toLinearEquiv.symm
  map_mem_grading _ _ hy := mem_grading_of_map_mem e.toLinearEquiv e.map_mem_grading hy
  map_op y := e.toLinearEquiv.injective (by
    rw [e.toLinearEquiv.apply_symm_apply, e.map_op, e.toLinearEquiv.apply_symm_apply])

/-- Transitivity of `GradedKTModule.Equiv`. -/
def trans {M : GradedKTModule.{u, v} k d} {N : GradedKTModule.{u, w} k d}
    {P : GradedKTModule.{u, z} k d} (e₁ : M.Equiv N) (e₂ : N.Equiv P) : M.Equiv P where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_mem_grading _ _ hx := e₂.map_mem_grading (e₁.map_mem_grading hx)
  map_op x := by simp only [LinearEquiv.trans_apply, e₁.map_op, e₂.map_op]

/-- A graded `k[T]`-module equivalence both preserves and reflects grading membership. -/
theorem map_mem_grading_iff {M : GradedKTModule.{u, v} k d} {N : GradedKTModule.{u, w} k d}
    (e : M.Equiv N) {g : ℤ} {x : M.carrier} :
    e.toLinearEquiv x ∈ N.grading g ↔ x ∈ M.grading g :=
  ⟨fun hx ↦ by have := e.symm.map_mem_grading hx; simpa [Equiv.symm] using this,
    fun hx ↦ e.map_mem_grading hx⟩

/-- Image of each homogeneous piece under a graded `k[T]`-module equivalence. -/
theorem map_grading {M : GradedKTModule.{u, v} k d} {N : GradedKTModule.{u, w} k d}
    (e : M.Equiv N) (g : ℤ) :
    (M.grading g).map e.toLinearEquiv.toLinearMap = N.grading g := by
  ext y; simp only [Submodule.mem_map, LinearEquiv.coe_coe]
  exact ⟨by rintro ⟨x, hx, rfl⟩; exact e.map_mem_grading hx, fun hy ↦
    ⟨e.toLinearEquiv.symm y, e.symm.map_mem_grading hy, e.toLinearEquiv.apply_symm_apply y⟩⟩

/-- Graded-KT equivalence preserves `jordanDegreeType`. -/
theorem jordanDegreeType_eq {M : GradedKTModule.{u, v} k d} {N : GradedKTModule.{u, w} k d}
    (e : M.Equiv N) : M.jordanDegreeType = N.jordanDegreeType :=
  (Module.End.jordanDegreeType_eq_of_graded_equiv e.toLinearEquiv e.map_grading
    M.isHomogeneous_op M.isNilpotent_op N.isHomogeneous_op N.isNilpotent_op e.map_op).symm

end Equiv

/-- Degree-shift `M(s)` of a graded `k[T]`-module: its degree-`p` piece is `M.grading (p + s)`. -/
@[expose] noncomputable def shift (M : GradedKTModule.{u, v} k d) (s : ℤ) :
    GradedKTModule.{u, v} k d where
  carrier := M.carrier
  addCommGroup := M.addCommGroup
  module := M.module
  finiteDimensional := M.finiteDimensional
  grading := TauCeti.Graded.shift M.grading s
  decomp :=
    (by
      have hcomp : M.grading ∘ Equiv.addRight s = TauCeti.Graded.shift M.grading s :=
        funext fun p ↦ (TauCeti.Graded.shift_apply M.grading s p).symm
      exact hcomp ▸ (DirectSum.Decomposition.isInternal M.grading).comp_equiv (Equiv.addRight s) :
      DirectSum.IsInternal (TauCeti.Graded.shift M.grading s)).chooseDecomposition
  op := M.op
  isHomogeneous_op :=
    (TauCeti.LinearMap.isHomogeneous_shift_target_iff.trans
      TauCeti.LinearMap.isHomogeneous_shift_source_iff).mpr (by simpa using M.isHomogeneous_op)
  isNilpotent_op := M.isNilpotent_op

@[simp] theorem shift_carrier (M : GradedKTModule.{u, v} k d) (s : ℤ) :
    (M.shift s).carrier = M.carrier := rfl

@[simp] theorem shift_grading (M : GradedKTModule.{u, v} k d) (s g : ℤ) :
    (M.shift s).grading g = M.grading (g + s) :=
  TauCeti.Graded.shift_apply M.grading s g

@[simp] theorem shift_op (M : GradedKTModule.{u, v} k d) (s : ℤ) :
    (M.shift s).op = M.op := rfl

/-- Shifting degrees by `s` shifts every head degree in `jordanDegreeType` by `-s`. -/
theorem shift_jordanDegreeType (M : GradedKTModule.{u, v} k d) (s : ℤ) :
    (M.shift s).jordanDegreeType = M.jordanDegreeType.map (fun p ↦ (p.1, p.2 - s)) := by
  obtain ⟨ι, _, c, deg, hc⟩ := Module.End.exists_homogeneous_jordanChainBasis
    (𝒜 := M.grading) M.isHomogeneous_op M.isNilpotent_op
  let c' : (M.shift s).op.JordanChainBasis ι :=
    { len := c.len, head := c.head, len_pos := c.len_pos
      pow_len_apply_head := c.pow_len_apply_head
      linearIndependent := c.linearIndependent, span_eq_top := c.span_eq_top }
  have hc' : c'.IsHomogeneous (M.shift s).grading (fun i ↦ deg i - s) := fun i ↦ by
    rw [shift_grading, sub_add_cancel]; exact hc i
  rw [M.jordanDegreeType_eq_of_chain c deg hc,
    (M.shift s).jordanDegreeType_eq_of_chain c' (fun i ↦ deg i - s) hc',
    Module.End.JordanChainBasis.degreeType_def, Module.End.JordanChainBasis.degreeType_def,
    Multiset.map_map]
  rfl

end Basic

end GradedKTModule

section DeltaOp

/-- Forward shift linear endomorphism on `Fin r → k` sending `e_i ↦ e_{i + 1}` and `e_{r-1} ↦ 0`. -/
@[expose] def deltaOp (k : Type u) [Semiring k] (r : ℕ) : Module.End k (Fin r → k) where
  toFun x i := if h : 0 < (i : ℕ) then x ⟨i - 1, by omega⟩ else 0
  map_add' _ _ := by ext i; by_cases h : 0 < (i : ℕ) <;> simp [h]
  map_smul' _ _ := by ext i; by_cases h : 0 < (i : ℕ) <;> simp [h]

@[simp] theorem deltaOp_apply (k : Type u) [Semiring k] (r : ℕ) (x : Fin r → k) (i : Fin r) :
    deltaOp k r x i = if h : 0 < (i : ℕ) then x ⟨i - 1, by omega⟩ else 0 := rfl

/-- Applying `deltaOp k r` to the `m`-th standard basis vector. -/
theorem deltaOp_single (k : Type u) [Semiring k] (r : ℕ) (m : Fin r) :
    deltaOp k r (Pi.single m (1 : k)) =
      if h : (m : ℕ) + 1 < r then Pi.single ⟨m + 1, h⟩ (1 : k) else 0 := by
  ext i; rw [deltaOp_apply]
  split_ifs with hi hm hm <;>
    simp only [Pi.single_apply, Fin.ext_iff, Pi.zero_apply] <;>
    split_ifs <;> first | rfl | omega

/-- Applying `(deltaOp k r) ^ s` to the `m`-th standard basis vector. -/
theorem pow_deltaOp_single (k : Type u) [Semiring k] (r s : ℕ) (m : Fin r) :
    ((deltaOp k r) ^ s) (Pi.single m (1 : k)) =
      if h : (m : ℕ) + s < r then Pi.single ⟨m + s, h⟩ (1 : k) else 0 := by
  induction s with
  | zero => simp [Module.End.one_eq_id]
  | succ s ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    by_cases hs : (m : ℕ) + s < r
    · simp only [hs, ↓reduceDIte, deltaOp_single]
      by_cases hs1 : (m : ℕ) + (s + 1) < r
      · have hs1' : ((⟨(m : ℕ) + s, hs⟩ : Fin r) : ℕ) + 1 < r := by simpa [add_assoc] using hs1
        simp [hs1, add_assoc]
      · have hs1' : ¬ ((⟨(m : ℕ) + s, hs⟩ : Fin r) : ℕ) + 1 < r := by simpa [add_assoc] using hs1
        simp [hs1, hs1']
    · have hs1 : ¬ (m : ℕ) + (s + 1) < r := by omega
      simp [hs, hs1]

end DeltaOp

section DeltaModule

/-- Grading on `Fin r → k` placing the `i`-th basis vector in degree `j + (i : ℤ)`. -/
@[expose] noncomputable def deltaGrading (k : Type u) [Field k] (r : ℕ) (j : ℤ) :
    ℤ → Submodule k (Fin r → k) :=
  fun p ↦ Submodule.span k (Pi.basisFun k (Fin r) '' {i : Fin r | j + (i : ℤ) = p})

/-- The cyclic graded `k[T]`-module `δ_r(-j)` of dimension `r` generated in degree `j`
(supported in degrees `j, ..., j + r - 1` when `r ≥ 1`). -/
@[expose] noncomputable def GradedKTModule.deltaModule (k : Type u) [Field k] (r : ℕ)
    (j : ℤ) : GradedKTModule.{u, u} k 1 where
  carrier := Fin r → k
  grading := deltaGrading k r j
  decomp := ((Pi.basisFun k (Fin r)).isInternal_span_image_fiber
    (fun i : Fin r ↦ j + (i : ℤ))).chooseDecomposition
  op := deltaOp k r
  isHomogeneous_op := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; intro p x hx
    refine Submodule.span_induction ?_ (by rw [map_zero]; exact zero_mem _)
      (fun _ _ _ _ h1 h2 ↦ by rw [map_add]; exact add_mem h1 h2)
      (fun _ _ _ h1 ↦ by rw [map_smul]; exact smul_mem _ _ h1) hx
    rintro _ ⟨i, hi, rfl⟩; simp only [Pi.basisFun_apply, deltaOp_single]
    split_ifs with hlt
    · have hdeg : p + (1 : ℕ) = j + ((⟨(i : ℕ) + 1, hlt⟩ : Fin r) : ℤ) := by
        have hi' : j + (i : ℕ) = p := hi; push_cast; linarith
      rw [show (p + ((1 : ℕ) : ℤ)) = j + ((⟨(i : ℕ) + 1, hlt⟩ : Fin r) : ℤ) from hdeg]
      exact Submodule.subset_span ⟨⟨i + 1, hlt⟩, rfl, by simp⟩
    · exact zero_mem _
  isNilpotent_op := ⟨r, (Pi.basisFun k (Fin r)).ext fun m ↦ by simp [pow_deltaOp_single]⟩

@[simp] theorem GradedKTModule.deltaModule_carrier (k : Type u) [Field k] (r : ℕ)
    (j : ℤ) : (GradedKTModule.deltaModule k r j).carrier = (Fin r → k) := rfl

@[simp] theorem GradedKTModule.deltaModule_grading (k : Type u) [Field k] (r : ℕ)
    (j : ℤ) : (GradedKTModule.deltaModule k r j).grading = deltaGrading k r j := rfl

@[simp] theorem GradedKTModule.deltaModule_op (k : Type u) [Field k] (r : ℕ)
    (j : ℤ) : (GradedKTModule.deltaModule k r j).op = deltaOp k r := rfl

private theorem single_mem_deltaGrading {k : Type u} [Field k] (r : ℕ) (j : ℤ) (i : Fin r) :
    Pi.single i (1 : k) ∈ deltaGrading k r j (j + (i : ℤ)) :=
  Submodule.subset_span ⟨i, rfl, by simp⟩

private theorem deltaOp_jordanDegreeType (k : Type u) [Field k] (r : ℕ) (hr : 1 ≤ r) (j : ℤ)
    (inst : DirectSum.Decomposition (deltaGrading k r j))
    (h_hom : TauCeti.LinearMap.IsHomogeneous (deltaOp k r)
      (deltaGrading k r j) (deltaGrading k r j) (1 : ℤ))
    (h_nil : IsNilpotent (deltaOp k r)) :
    @Module.End.jordanDegreeType k (Fin r → k) _ _ _ _ ℤ _ _
      (deltaGrading k r j) inst (1 : ℤ) (deltaOp k r) h_hom h_nil = {(r, j)} := by
  let e : (Σ _ : Unit, Fin r) ≃ Fin r := Equiv.uniqueSigma (fun _ : Unit ↦ Fin r)
  have hfn : (fun p : Σ _ : Unit, Fin r ↦
      ((deltaOp k r) ^ (p.2 : ℕ)) (Pi.single (⟨0, hr⟩ : Fin r) (1 : k))) =
      (Pi.basisFun k (Fin r)) ∘ e := by
    funext ⟨_, m⟩
    change ((deltaOp k r) ^ (m : ℕ)) (Pi.single (⟨0, hr⟩ : Fin r) (1 : k)) =
      Pi.basisFun k (Fin r) m
    rw [pow_deltaOp_single]; simp [m.isLt, Pi.basisFun_apply]
  let c : (deltaOp k r).JordanChainBasis Unit :=
    { len := fun _ ↦ r, head := fun _ ↦ Pi.single (⟨0, hr⟩ : Fin r) (1 : k), len_pos := fun _ ↦ hr
      pow_len_apply_head := fun _ ↦ by simp [pow_deltaOp_single]
      linearIndependent := by
        rw [hfn]; exact (Pi.basisFun k (Fin r)).linearIndependent.comp e e.injective
      span_eq_top := by rw [hfn, EquivLike.range_comp]; exact (Pi.basisFun k (Fin r)).span_eq }
  have hc : c.IsHomogeneous (deltaGrading k r j) (fun _ ↦ j) := fun _ ↦ by
    simpa using single_mem_deltaGrading (k := k) r j ⟨0, hr⟩
  rw [@Module.End.JordanChainBasis.jordanDegreeType_eq k (Fin r → k) _ _ _ _ ℤ _ _
    (deltaGrading k r j) inst (1 : ℤ) (deltaOp k r) Unit _ c (fun _ ↦ j) hc h_hom h_nil,
    Module.End.JordanChainBasis.degreeType_def]
  simp [c]

/-- The Jordan degree type of `δ_r(-j)` is the singleton `{(r, j)}`. -/
theorem GradedKTModule.deltaModule_jordanDegreeType (k : Type u) [Field k] (r : ℕ) (hr : 1 ≤ r)
    (j : ℤ) : (GradedKTModule.deltaModule k r j).jordanDegreeType = {(r, j)} := by
  rw [GradedKTModule.jordanDegreeType_def]
  exact deltaOp_jordanDegreeType k r hr j _ _ _

/-- Shifting `δ_r(0)` by `-j` recovers `δ_r(-j)`. -/
def GradedKTModule.deltaModuleEquivShift (k : Type u) [Field k] (r : ℕ) (j : ℤ) :
    (GradedKTModule.deltaModule k r j).Equiv
      ((GradedKTModule.deltaModule k r 0).shift (-j)) where
  toLinearEquiv := LinearEquiv.refl k (Fin r → k)
  map_mem_grading g x hx := by
    let y : Fin r → k := x
    change y ∈ deltaGrading k r j g at hx
    change y ∈ TauCeti.Graded.shift (deltaGrading k r 0) (-j) g
    rw [TauCeti.Graded.shift_apply]
    refine Submodule.span_induction ?_ (zero_mem _) (fun _ _ _ _ h1 h2 ↦ add_mem h1 h2)
      (fun _ _ _ h1 ↦ smul_mem _ _ h1) hx
    rintro _ ⟨i, hi, rfl⟩
    refine Submodule.subset_span ⟨i, ?_, rfl⟩
    change j + (i : ℤ) = g at hi; change (0 : ℤ) + (i : ℤ) = g + -j; omega
  map_op _ := rfl

/-- Explicit `k`-linear equivalence between `Fin r → k` and `k[X] / (X^r)` intertwining
`deltaOp k r` with multiplication by `X`. -/
noncomputable def deltaEquivPolynomialQuotient (k : Type u) [Field k] (r : ℕ) :
    (Fin r → k) ≃ₗ[k] (Polynomial k ⧸ Ideal.span {(Polynomial.X : Polynomial k) ^ r}) :=
  let I : Ideal (Polynomial k) := Ideal.span {(Polynomial.X : Polynomial k) ^ r}
  let f : (Fin r → k) →ₗ[k] (Polynomial k ⧸ I) :=
    (Pi.basisFun k (Fin r)).constr k fun i ↦ Ideal.Quotient.mk I (Polynomial.X ^ (i : ℕ))
  let g : (Polynomial k ⧸ I) →ₗ[k] (Fin r → k) :=
    Submodule.liftQ (I.restrictScalars k)
      { toFun := fun p i ↦ p.coeff (i : ℕ), map_add' := fun _ _ ↦ by ext; simp
        map_smul' := fun _ _ ↦ by ext; simp }
      (fun p hp ↦ by
        rw [LinearMap.mem_ker]; change p ∈ I at hp; rw [Ideal.mem_span_singleton] at hp
        ext i; exact (Polynomial.X_pow_dvd_iff.mp hp) i i.isLt)
  have hf_sum : ∀ y : Fin r → k, f y =
      Ideal.Quotient.mk I (∑ m : Fin r, Polynomial.C (y m) * Polynomial.X ^ (m : ℕ)) := fun y ↦ by
    have hy : y = ∑ m : Fin r, y m • Pi.single m (1 : k) := by
      simpa using ((Pi.basisFun k (Fin r)).sum_repr y).symm
    conv_lhs => rw [hy]
    rw [map_sum, ← Ideal.Quotient.mkₐ_eq_mk k I, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, show f (Pi.single m (1 : k)) = Ideal.Quotient.mkₐ k I (Polynomial.X ^ (m : ℕ)) by
      simp [f], ← map_smul, Polynomial.smul_eq_C_mul]
  have hcoeff : ∀ (h : Fin r → Polynomial k) (d : ℕ),
      (∑ m : Fin r, h m).coeff d = ∑ m : Fin r, (h m).coeff d := fun h d ↦ by
    simpa only [← Polynomial.lcoeff_apply] using map_sum (Polynomial.lcoeff k d) h Finset.univ
  { toLinearMap := f, invFun := g
    left_inv := fun x ↦ by
      ext i; change g (f x) i = x i; rw [hf_sum]
      change (∑ m : Fin r, Polynomial.C (x m) * Polynomial.X ^ (m : ℕ)).coeff (i : ℕ) = x i
      rw [hcoeff, Finset.sum_eq_single i]
      · simp
      · intro m _ hmi; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.symm) hmi), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
    right_inv := fun z ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective z
      change f (fun i : Fin r ↦ p.coeff (i : ℕ)) = Ideal.Quotient.mk I p
      rw [hf_sum, Ideal.Quotient.eq]
      refine Ideal.mem_span_singleton.mpr (Polynomial.X_pow_dvd_iff.mpr fun d hd ↦ ?_)
      rw [Polynomial.coeff_sub, hcoeff, Finset.sum_eq_single ⟨d, hd⟩]
      · simp
      · intro m _ hmd; simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Fin.ext h.symm) hmd), mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _)) }

@[simp] theorem deltaEquivPolynomialQuotient_single (k : Type u) [Field k] (r : ℕ) (i : Fin r) :
    deltaEquivPolynomialQuotient k r (Pi.single i (1 : k)) =
      Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ r})
        (Polynomial.X ^ (i : ℕ)) := by
  simp [deltaEquivPolynomialQuotient]

/-- `deltaEquivPolynomialQuotient` intertwines `deltaOp k r` with multiplication by `X`. -/
theorem deltaEquivPolynomialQuotient_op (k : Type u) [Field k] (r : ℕ) (x : Fin r → k) :
    deltaEquivPolynomialQuotient k r (deltaOp k r x) =
      LinearMap.mulLeft k
        (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial k) ^ r}) Polynomial.X)
        (deltaEquivPolynomialQuotient k r x) := by
  have hx : x = ∑ i : Fin r, x i • Pi.single i (1 : k) := by
    simpa using ((Pi.basisFun k (Fin r)).sum_repr x).symm
  conv_lhs => rw [hx, map_sum, map_sum]
  conv_rhs => rw [hx, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, map_smul, map_smul]; congr 1
  rw [deltaOp_single, deltaEquivPolynomialQuotient_single]
  split_ifs with hlt
  · rw [deltaEquivPolynomialQuotient_single, LinearMap.mulLeft_apply, ← map_mul, ← pow_succ']
  · have hr_eq : (i : ℕ) + 1 = r := by omega
    rw [map_zero, LinearMap.mulLeft_apply, ← map_mul, ← pow_succ', hr_eq, eq_comm,
      Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (Set.mem_singleton _)

end DeltaModule

section TensorAndPiTensor

variable {k : Type u} [Field k]

/-- Total-degree `ℤ`-grading on the binary tensor product `M₁ ⊗[k] M₂`. -/
@[expose] def tensorGradingInt {M₁ : Type v} {M₂ : Type w} [AddCommMonoid M₁] [Module k M₁]
    [AddCommMonoid M₂] [Module k M₂]
    (𝒜₁ : ℤ → Submodule k M₁) (𝒜₂ : ℤ → Submodule k M₂) (g : ℤ) :
    Submodule k (M₁ ⊗[k] M₂) :=
  ⨆ p : ℤ × ℤ, ⨆ _ : p.1 + p.2 = g,
    Submodule.map₂ (TensorProduct.mk k M₁ M₂) (𝒜₁ p.1) (𝒜₂ p.2)

/-- Binary Leibniz tensor product `M ⊗[k] N` of graded `k[T]`-modules, with operator
`M.op ⊗ id + id ⊗ N.op`. -/
@[expose] noncomputable def GradedKTModule.tensor {d : ℕ}
    (M : GradedKTModule.{u, v} k d) (N : GradedKTModule.{u, w} k d) :
    GradedKTModule.{u, max v w} k d where
  carrier := M.carrier ⊗[k] N.carrier
  finiteDimensional := Module.Finite.of_basis
    ((Module.finBasis k M.carrier).tensorProduct (Module.finBasis k N.carrier))
  grading := tensorGradingInt M.grading N.grading
  decomp := ((DirectSum.IsInternal.tensorProduct M.grading N.grading
    (DirectSum.Decomposition.isInternal M.grading)
    (DirectSum.Decomposition.isInternal N.grading)).iSup_fiber
    fun p : ℤ × ℤ ↦ p.1 + p.2).chooseDecomposition
  op := M.op.rTensor N.carrier + N.op.lTensor M.carrier
  isHomogeneous_op := by
    rw [TauCeti.LinearMap.isHomogeneous_def]; intro g z hz
    have hle : tensorGradingInt M.grading N.grading g ≤
        (tensorGradingInt M.grading N.grading (g + ↑d)).comap
          (M.op.rTensor N.carrier + N.op.lTensor M.carrier) := by
      refine iSup_le fun p ↦ iSup_le fun hpq ↦ Submodule.map₂_le.mpr fun a ha b hb ↦ ?_
      simp only [Submodule.mem_comap, LinearMap.add_apply]
      refine Submodule.add_mem _ ?_ ?_
      · exact Submodule.mem_iSup_of_mem (p.1 + d, p.2) (Submodule.mem_iSup_of_mem
          (by omega) (Submodule.apply_mem_map₂ _ (M.isHomogeneous_op.map_mem ha) hb))
      · exact Submodule.mem_iSup_of_mem (p.1, p.2 + d) (Submodule.mem_iSup_of_mem
          (by omega) (Submodule.apply_mem_map₂ _ ha (N.isHomogeneous_op.map_mem hb)))
    exact hle hz
  isNilpotent_op := by
    have hr : IsNilpotent (M.op.rTensor N.carrier) :=
      let ⟨m, hm⟩ := M.isNilpotent_op
      ⟨m, by rw [LinearMap.rTensor_pow, hm, LinearMap.rTensor_zero]⟩
    have hl : IsNilpotent (N.op.lTensor M.carrier) :=
      let ⟨n, hn⟩ := N.isNilpotent_op
      ⟨n, by rw [LinearMap.lTensor_pow, hn, LinearMap.lTensor_zero]⟩
    exact (Module.End.commute_rTensor_lTensor (K := k) (V := M.carrier) (W := N.carrier)
      M.op N.op).isNilpotent_add hr hl

@[simp] theorem GradedKTModule.tensor_carrier {d : ℕ}
    (M : GradedKTModule.{u, v} k d) (N : GradedKTModule.{u, w} k d) :
    (M.tensor N).carrier = (M.carrier ⊗[k] N.carrier) := rfl

@[simp] theorem GradedKTModule.tensor_grading {d : ℕ}
    (M : GradedKTModule.{u, v} k d) (N : GradedKTModule.{u, w} k d) :
    (M.tensor N).grading = tensorGradingInt M.grading N.grading := rfl

@[simp] theorem GradedKTModule.tensor_op {d : ℕ}
    (M : GradedKTModule.{u, v} k d) (N : GradedKTModule.{u, w} k d) :
    (M.tensor N).op = M.op.rTensor N.carrier + N.op.lTensor M.carrier := rfl

private theorem isInternal_totalDegreePiece {ι : Type w} [Fintype ι] {d : ℕ}
    (M : ι → GradedKTModule.{u, v} k d) :
    DirectSum.IsInternal (TauCeti.PiTensorProduct.totalDegreePiece ι fun i ↦ (M i).grading) := by
  classical
  have hbas : ∀ i : ι, ∃ (ι₀ : Type) (_ : Fintype ι₀)
      (c : Module.End.JordanChainBasis (0 : Module.End k (M i).carrier) ι₀) (deg : ι₀ → ℤ),
      c.IsHomogeneous (M i).grading deg := fun i ↦
    Module.End.exists_homogeneous_jordanChainBasis (𝒜 := (M i).grading)
      (TauCeti.LinearMap.isHomogeneous_zero _ _ (0 : ℤ)) IsNilpotent.zero
  choose ι_i instFin c_i deg_i hc_i using hbas
  let κ := fun i : ι ↦ Σ a : ι_i i, Fin ((c_i i).len a)
  let b : ∀ i : ι, Basis (κ i) k (M i).carrier := fun i ↦ (c_i i).basis
  let deg : ∀ i : ι, κ i → ℤ := fun i p ↦ deg_i i p.1
  have hb_mem : ∀ (i : ι) (p : κ i), b i p ∈ (M i).grading (deg i p) := fun i p ↦ by
    dsimp [b, deg]; rw [(c_i i).basis_apply p]
    simpa using (c_i i).pow_apply_head_mem (TauCeti.LinearMap.isHomogeneous_zero _ _ (0 : ℤ))
      (hc_i i) p.1 (p.2 : ℕ)
  let B := _root_.Basis.piTensorProduct b
  let W : (Π i, κ i) → ℤ := fun p ↦ ∑ i, deg i (p i)
  have hEq : TauCeti.PiTensorProduct.totalDegreePiece ι (fun i ↦ (M i).grading) =
      fun g ↦ Submodule.span k (B '' {p | W p = g}) := by
    funext g; apply le_antisymm
    · refine TauCeti.PiTensorProduct.totalDegreePiece_le_iff.2 fun d x hx hd ↦ ?_
      rw [← B.sum_repr (PiTensorProduct.tprod k x)]
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hp : W p = g
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
      · obtain ⟨i₀, hi₀⟩ : ∃ i, deg i (p i) ≠ d i := by
          by_contra! hall
          exact hp (by simp only [W, ← hd]; exact Finset.sum_congr rfl fun i _ ↦ hall i)
        have hdec : (DirectSum.decompose (M i₀).grading (x i₀) (deg i₀ (p i₀)) :
            (M i₀).carrier) = 0 := by
          simp [DirectSum.decompose_of_mem_ne (M i₀).grading (hx i₀) hi₀.symm]
        have hdec' : (DirectSum.decompose (M i₀).grading (x i₀) (deg i₀ (p i₀)) :
            (M i₀).carrier) =
            ∑ c : κ i₀, (if deg i₀ c = deg i₀ (p i₀) then (b i₀).repr (x i₀) c else 0) •
              b i₀ c := by
          conv_lhs => rw [← (b i₀).sum_repr (x i₀), DirectSum.decompose_sum,
            DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [DirectSum.decompose_smul, DirectSum.smul_apply, SetLike.val_smul]
          by_cases hc : deg i₀ c = deg i₀ (p i₀)
          · simp [hc, DirectSum.decompose_of_mem_same ((M i₀).grading) (hc ▸ hb_mem i₀ c)]
          · simp [hc, DirectSum.decompose_of_mem_ne ((M i₀).grading) (hb_mem i₀ c) hc]
        have hzero : (b i₀).repr (x i₀) (p i₀) = 0 := by
          have := (Fintype.linearIndependent_iff.mp (b i₀).linearIndependent)
            (fun c ↦ if deg i₀ c = deg i₀ (p i₀) then (b i₀).repr (x i₀) c else 0)
            (hdec'.symm.trans hdec) (p i₀)
          simpa using this
        have hcoeff0 : B.repr (PiTensorProduct.tprod k x) p = 0 := by
          change (_root_.Basis.piTensorProduct b).repr (PiTensorProduct.tprod k x) p = 0
          rw [Basis.piTensorProduct_repr_tprod_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) hzero
        rw [hcoeff0, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.span_le.mpr ?_; rintro _ ⟨p, hp, rfl⟩
      rw [Basis.piTensorProduct_apply, ← hp]
      exact TauCeti.PiTensorProduct.tprod_mem_totalDegreePiece fun i ↦ hb_mem i (p i)
  rw [hEq]; exact B.isInternal_span_image_fiber W

private theorem isNilpotent_slotSum {ι : Type w} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : ι → GradedKTModule.{u, v} k d) :
    IsNilpotent (TauCeti.PiTensorProduct.slotSum ι fun i ↦ (M i).op) := by
  let T : ι → Module.End k (⨂[k] i, (M i).carrier) := fun i ↦
    PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i (M i).op)
  have hcomm : ∀ i j : ι, Commute (T i) (T j) := fun i j ↦ by
    change T i * T j = T j * T i
    rw [Module.End.mul_eq_comp, Module.End.mul_eq_comp]
    dsimp only [T]; rw [← PiTensorProduct.map_comp, ← PiTensorProduct.map_comp]
    congr 1; ext l
    rcases eq_or_ne l i with rfl | hli <;> rcases eq_or_ne l j with rfl | hlj <;> simp [*]
  have hnil : ∀ i : ι, IsNilpotent (T i) := fun i ↦ by
    obtain ⟨m, hm⟩ := (M i).isNilpotent_op; refine ⟨m, ?_⟩
    have hpow : ∀ n : ℕ, T i ^ n =
        PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i ((M i).op ^ n)) := by
      intro n; induction n with
      | zero =>
        rw [pow_zero, Module.End.one_eq_id, pow_zero]; symm
        convert PiTensorProduct.map_id using 2
        ext l; by_cases hl : l = i <;> simp [hl, Module.End.one_eq_id]
      | succ n ih =>
        rw [pow_succ', Module.End.mul_eq_comp, ih]; dsimp only [T]
        rw [← PiTensorProduct.map_comp]; congr 1; ext l
        by_cases hl : l = i
        · subst hl; simp [pow_succ', Module.End.mul_eq_comp]
        · simp [hl]
    rw [hpow m, hm]; ext x
    change PiTensorProduct.map (Function.update (fun _ ↦ LinearMap.id) i 0)
      (PiTensorProduct.tprod k x) = 0
    rw [PiTensorProduct.map_tprod]; exact (PiTensorProduct.tprod k).map_coord_zero i (by simp)
  have hsum : ∀ s : Finset ι, IsNilpotent (∑ i ∈ s, T i) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (Commute.sum_right _ _ _ fun i _ ↦ hcomm a i).isNilpotent_add (hnil a) ih
  have hslot : TauCeti.PiTensorProduct.slotSum ι (fun i ↦ (M i).op) = ∑ i, T i := by
    ext x; simp only [LinearMap.compMultilinearMap_apply, TauCeti.PiTensorProduct.slotSum_tprod,
      LinearMap.sum_apply, T, PiTensorProduct.map_tprod]
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ (funext fun j ↦ ?_)
    rcases eq_or_ne j i with rfl | hj <;> simp [*]
  rw [hslot]; exact hsum Finset.univ

/-- Arbitrary finite Leibniz tensor product `⨂ᵢ Mᵢ` of graded `k[T]`-modules, with
operator `∑ i, (id ⊗ ... ⊗ Mᵢ.op ⊗ ... ⊗ id)` (`TauCeti.PiTensorProduct.slotSum`). -/
@[expose] noncomputable def GradedKTModule.piTensor {ι : Type w} [Fintype ι] [DecidableEq ι]
    {d : ℕ} (M : ι → GradedKTModule.{u, v} k d) :
    GradedKTModule.{u, max u v w} k d where
  carrier := ⨂[k] i, (M i).carrier
  finiteDimensional := Module.Finite.of_basis
    (_root_.Basis.piTensorProduct (fun i ↦ Module.finBasis k (M i).carrier))
  grading := TauCeti.PiTensorProduct.totalDegreePiece ι (fun i ↦ (M i).grading)
  decomp := (by exact isInternal_totalDegreePiece M : DirectSum.IsInternal _).chooseDecomposition
  op := TauCeti.PiTensorProduct.slotSum ι (fun i ↦ (M i).op)
  isHomogeneous_op := TauCeti.PiTensorProduct.isHomogeneous_slotSum fun i ↦ (M i).isHomogeneous_op
  isNilpotent_op := by exact isNilpotent_slotSum M

@[simp] theorem GradedKTModule.piTensor_carrier {ι : Type w} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : ι → GradedKTModule.{u, v} k d) :
    (GradedKTModule.piTensor M).carrier = (⨂[k] i, (M i).carrier) := rfl

@[simp] theorem GradedKTModule.piTensor_grading {ι : Type w} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : ι → GradedKTModule.{u, v} k d) :
    (GradedKTModule.piTensor M).grading =
      TauCeti.PiTensorProduct.totalDegreePiece ι (fun i ↦ (M i).grading) := rfl

@[simp] theorem GradedKTModule.piTensor_op {ι : Type w} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (M : ι → GradedKTModule.{u, v} k d) :
    (GradedKTModule.piTensor M).op = TauCeti.PiTensorProduct.slotSum ι (fun i ↦ (M i).op) := rfl

/-- Over a subsingleton index type, `piTensor M` is isomorphic as a graded `k[T]`-module to
the single factor `M i₀`. -/
noncomputable def GradedKTModule.piTensorSubsingletonEquiv {ι : Type w} [Fintype ι] [DecidableEq ι]
    [Subsingleton ι] {d : ℕ} (M : ι → GradedKTModule.{u, v} k d) (i₀ : ι) :
    (GradedKTModule.piTensor M).Equiv (M i₀) where
  toLinearEquiv := PiTensorProduct.subsingletonEquiv (R := k) (s := fun i ↦ (M i).carrier) i₀
  map_mem_grading _ _ hx := by
    have h := (TauCeti.PiTensorProduct.isHomogeneous_subsingletonEquiv
      (R := k) (ℳ := fun i ↦ (M i).grading) i₀).map_mem hx
    rw [add_zero] at h; exact h
  map_op x := TauCeti.PiTensorProduct.subsingletonEquiv_slotSum i₀ (fun i ↦ (M i).op) x

end TensorAndPiTensor

section MonomialCI

/-- The monomial complete intersection ideal `(X₀^{c₀}, ..., X_{n-1}^{c_{n-1}})`. -/
@[expose] noncomputable def GradedKTModule.monomialCIIdeal (k : Type u) [CommSemiring k] {n : ℕ}
    (c : Fin n → ℕ) : Ideal (MvPolynomial (Fin n) k) :=
  Ideal.span (Set.range fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ c i)

/-- Definitional characterization of `GradedKTModule.monomialCIIdeal`. -/
theorem GradedKTModule.monomialCIIdeal_def (k : Type u) [CommSemiring k] {n : ℕ} (c : Fin n → ℕ) :
    GradedKTModule.monomialCIIdeal k c =
      Ideal.span (Set.range fun i : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) k) ^ c i) :=
  rfl

/-- Characterization of `monomialCIIdeal` as an ideal generated by monomials. -/
theorem GradedKTModule.monomialCIIdeal_eq_span_monomial {R : Type*} [CommSemiring R] {n : ℕ}
    (c : Fin n → ℕ) :
    GradedKTModule.monomialCIIdeal R c =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        Set.range (fun i : Fin n ↦ Finsupp.single i (c i))) := by
  rw [monomialCIIdeal_def]; congr 1; ext p; simp [MvPolynomial.X_pow_eq_monomial]

/-- `GradedKTModule.monomialCIIdeal` is a monomial ideal. -/
theorem GradedKTModule.isMonomialIdeal_monomialCIIdeal (R : Type*) [CommSemiring R] {n : ℕ}
    (c : Fin n → ℕ) :
    MvPolynomial.IsMonomialIdeal (GradedKTModule.monomialCIIdeal R c) := by
  rw [monomialCIIdeal_eq_span_monomial]; exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Membership criterion for monic monomials in `monomialCIIdeal`. -/
theorem GradedKTModule.monomial_one_mem_monomialCIIdeal_iff {R : Type*} [CommSemiring R]
    [Nontrivial R] {n : ℕ} (c : Fin n → ℕ) (α : Fin n →₀ ℕ) :
    MvPolynomial.monomial α (1 : R) ∈ GradedKTModule.monomialCIIdeal R c ↔
      ∃ i : Fin n, c i ≤ α i := by
  rw [monomialCIIdeal_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image]
  simp [one_ne_zero, Finsupp.single_le_iff]

/-- The monomial complete intersection `k[X₀, ..., X_{n-1}] / (X₀^{c₀}, ..., X_{n-1}^{c_{n-1}})`
viewed as a graded nilpotent `k[T]`-module with `T` acting as multiplication by `∑ i, X i`. -/
@[expose] noncomputable def GradedKTModule.monomialCI (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) : GradedKTModule.{u, u} k 1 :=
  let _ := MvPolynomial.gradedAlgebra (R := k) (σ := Fin n)
  let _ := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece
    (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)
    (GradedKTModule.isMonomialIdeal_monomialCIIdeal k c).isHomogeneous
  { carrier := MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c
    finiteDimensional := by
      classical
      exact (MvPolynomial.finiteDimensional_quotient_monomial_iff_finite
        (GradedKTModule.isMonomialIdeal_monomialCIIdeal k c)).mpr <|
        (Set.finite_range (fun p : Π i : Fin n, Fin (c i) ↦
          Finsupp.equivFunOnFinite.symm fun i ↦ (p i : ℕ))).subset fun α hα ↦ by
          rw [Set.mem_ofPred_eq, GradedKTModule.monomial_one_mem_monomialCIIdeal_iff] at hα
          push Not at hα; exact ⟨fun i ↦ ⟨α i, hα i⟩, by ext i; simp⟩
    grading := TauCeti.Graded.extendByZero (TauCeti.GradedAlgebra.quotientPiece
      (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c))
    decomp :=
      (TauCeti.Graded.isInternal_extendByZero_iff.mpr
        (DirectSum.Decomposition.isInternal _)).chooseDecomposition
    op := LinearMap.mulLeft k (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c)
      (∑ i : Fin n, MvPolynomial.X i))
    isHomogeneous_op := by
      rw [TauCeti.LinearMap.isHomogeneous_def]
      intro d x hx
      rcases lt_or_ge d 0 with hd | hd
      · rw [TauCeti.Graded.extendByZero_of_neg _ hd, Submodule.mem_bot] at hx
        rw [hx, map_zero]
        exact Submodule.zero_mem _
      · lift d to ℕ using hd
        rw [TauCeti.Graded.extendByZero_natCast] at hx
        rw [show (d : ℤ) + ((1 : ℕ) : ℤ) = ((d + 1 : ℕ) : ℤ) by omega,
          TauCeti.Graded.extendByZero_natCast, LinearMap.mulLeft_apply, add_comm d 1]
        exact TauCeti.GradedAlgebra.mul_mem_quotientPiece _ _
          (TauCeti.GradedAlgebra.mk_mem_quotientPiece _ _
            (MvPolynomial.sum_X_mem_homogeneousSubmodule_one (Fin n) k)) hx
    isNilpotent_op := by
      classical
      let I := GradedKTModule.monomialCIIdeal k c; let N := (∑ i : Fin n, c i) + 1
      have hpow : (∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k)) ^ N ∈ I := by
        rw [(GradedKTModule.isMonomialIdeal_monomialCIIdeal k c).mem_iff]; intro α hα
        have hhom :
            ((∑ i : Fin n, (MvPolynomial.X i : MvPolynomial (Fin n) k)) ^ N).IsHomogeneous N :=
          (MvPolynomial.mem_homogeneousSubmodule N _).mp (by
            simpa using TauCeti.sum_smul_X_pow_mem_homogeneousSubmodule (σ := Fin n) (R := k)
              (fun _ ↦ 1) N)
        have hdeg : ∑ i : Fin n, α i = N := by
          rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
          exact hhom (MvPolynomial.mem_support_iff.mp hα)
        refine (GradedKTModule.monomial_one_mem_monomialCIIdeal_iff c α).mpr ?_
        by_contra! hall
        have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hall i).le; omega
      refine ⟨N, LinearMap.ext fun x ↦ ?_⟩
      have hmul : ∀ m : ℕ,
          (LinearMap.mulLeft k (Ideal.Quotient.mk I (∑ i : Fin n, MvPolynomial.X i)) ^ m) x =
            (Ideal.Quotient.mk I (∑ i : Fin n, MvPolynomial.X i)) ^ m * x := fun m ↦ by
        induction m with
        | zero => simp [Module.End.one_eq_id]
        | succ m ih =>
          rw [pow_succ', mul_apply_eq_comp, LinearMap.mulLeft_apply, ih, ← mul_assoc, ← pow_succ']
      rw [hmul N, ← map_pow, Ideal.Quotient.eq_zero_iff_mem.mpr hpow, zero_mul,
        LinearMap.zero_apply] }

@[simp] theorem GradedKTModule.monomialCI_carrier (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) :
    (GradedKTModule.monomialCI k c).carrier =
      (MvPolynomial (Fin n) k ⧸ GradedKTModule.monomialCIIdeal k c) := rfl

@[simp] theorem GradedKTModule.monomialCI_grading (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) :
    (GradedKTModule.monomialCI k c).grading =
      TauCeti.Graded.extendByZero (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) (GradedKTModule.monomialCIIdeal k c)) := rfl

@[simp] theorem GradedKTModule.monomialCI_op (k : Type u) [Field k] {n : ℕ} (c : Fin n → ℕ) :
    (GradedKTModule.monomialCI k c).op =
      LinearMap.mulLeft k (Ideal.Quotient.mk (GradedKTModule.monomialCIIdeal k c)
        (∑ i : Fin n, MvPolynomial.X i)) := rfl

/-- **Han–Monsky decomposition isomorphism**: when `∀ i, 1 ≤ c i`, the monomial complete
intersection `k[X₀, ..., X_{n-1}] / (X₀^{c₀}, ..., X_{n-1}^{c_{n-1}})` with multiplication by
`∑ i, X i` is isomorphic as a graded `k[T]`-module to the Leibniz tensor product
`⨂ᵢ δ_{cᵢ}(0)`. -/
noncomputable def GradedKTModule.monomialCIEquivPiTensor (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) :
    (GradedKTModule.monomialCI k c).Equiv
      (GradedKTModule.piTensor fun i ↦ GradedKTModule.deltaModule k (c i) 0) := by
  classical
  let I := GradedKTModule.monomialCIIdeal k c
  let b : ∀ i : Fin n, Basis (Fin (c i)) k (Fin (c i) → k) := fun i ↦ Pi.basisFun k (Fin (c i))
  let B : Basis (Π i : Fin n, Fin (c i)) k (⨂[k] i : Fin n, (Fin (c i) → k)) :=
    _root_.Basis.piTensorProduct b
  let exp : (Π i : Fin n, Fin (c i)) → (Fin n →₀ ℕ) := fun p ↦
    Finsupp.equivFunOnFinite.symm (fun i ↦ (p i : ℕ))
  have hexp_apply : ∀ (p : Π i : Fin n, Fin (c i)) (i : Fin n), exp p i = (p i : ℕ) :=
    fun p i ↦ congrFun (Finsupp.equivFunOnFinite.apply_symm_apply (fun j ↦ (p j : ℕ))) i
  let φPoly : MvPolynomial (Fin n) k →ₗ[k] (⨂[k] i : Fin n, (Fin (c i) → k)) :=
    { toFun := fun f ↦ ∑ p : Π i : Fin n, Fin (c i), f.coeff (exp p) • B p
      map_add' := fun f g ↦ by
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r f ↦ by
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, mul_smul, Finset.smul_sum,
          RingHom.id_apply] }
  have hφ_ker : I.restrictScalars k ≤ LinearMap.ker φPoly := fun f hf ↦ by
    change f ∈ I at hf; rw [LinearMap.mem_ker]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    have hnot : exp p ∉ f.support := fun hmem ↦ by
      obtain ⟨i, hi⟩ := (GradedKTModule.monomial_one_mem_monomialCIIdeal_iff (R := k) c (exp p)).mp
        ((GradedKTModule.isMonomialIdeal_monomialCIIdeal k c).mem_iff.mp hf (exp p) hmem)
      have := (p i).isLt; rw [hexp_apply] at hi; omega
    rw [MvPolynomial.notMem_support_iff.mp hnot, zero_smul]
  let toP : (MvPolynomial (Fin n) k ⧸ I) →ₗ[k] (⨂[k] i : Fin n, (Fin (c i) → k)) :=
    Submodule.liftQ (I.restrictScalars k) φPoly hφ_ker
  let fromP : (⨂[k] i : Fin n, (Fin (c i) → k)) →ₗ[k] (MvPolynomial (Fin n) k ⧸ I) :=
    B.constr k fun p ↦ Ideal.Quotient.mk I (MvPolynomial.monomial (exp p) 1)
  have hexp_inj : Function.Injective exp := fun p q hpq ↦ by
    ext i; have := congrArg (fun f : Fin n →₀ ℕ ↦ f i) hpq; rwa [hexp_apply, hexp_apply] at this
  have htoP_mon : ∀ α : Fin n →₀ ℕ,
      toP (Ideal.Quotient.mk I (MvPolynomial.monomial α (1 : k))) =
        if h : ∀ i, α i < c i then B (fun i ↦ ⟨α i, h i⟩) else 0 := fun α ↦ by
    change ∑ p : Π i : Fin n, Fin (c i), (MvPolynomial.monomial α (1 : k)).coeff (exp p) • B p = _
    by_cases hα : ∀ i, α i < c i
    · let p₀ : Π i : Fin n, Fin (c i) := fun i ↦ ⟨α i, hα i⟩
      have hp₀ : exp p₀ = α := Finsupp.ext fun i ↦ hexp_apply p₀ i
      rw [Finset.sum_eq_single p₀]
      · simp [hα, p₀, hp₀]
      · intro p _ hne
        have : exp p ≠ α := fun h ↦ hne (hexp_inj (h.trans hp₀.symm))
        simp [MvPolynomial.coeff_monomial, this.symm]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ p₀))
    · have h0 : ∀ p, (MvPolynomial.monomial α (1 : k)).coeff (exp p) = 0 := fun p ↦ by
        have : exp p ≠ α := fun h ↦ hα fun i ↦ by rw [← h, hexp_apply]; exact (p i).isLt
        simp [MvPolynomial.coeff_monomial, this.symm]
      simp [hα, h0]
  have hleft : ∀ x, fromP (toP x) = x := fun x ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    conv_lhs => rw [f.as_sum]
    conv_rhs => rw [f.as_sum]
    rw [← Ideal.Quotient.mkₐ_eq_mk k I, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hmon : MvPolynomial.monomial α (f.coeff α) = f.coeff α • MvPolynomial.monomial α (1 : k) :=
      by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    rw [hmon, map_smul, map_smul, map_smul, Ideal.Quotient.mkₐ_eq_mk, htoP_mon]; congr 1
    split_ifs with hα
    · simp only [fromP, Basis.constr_basis]
      exact congrArg (Ideal.Quotient.mk I)
        (congrArg (fun e ↦ MvPolynomial.monomial e (1 : k)) (Finsupp.ext fun i ↦ hexp_apply _ i))
    · simp only [map_zero]
      rw [eq_comm, Ideal.Quotient.eq_zero_iff_mem,
        GradedKTModule.monomial_one_mem_monomialCIIdeal_iff]
      push Not at hα; exact hα
  have hright : ∀ y, toP (fromP y) = y := fun y ↦ by
    rw [← B.sum_repr y, map_sum, map_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul]; congr 1
    simp only [fromP, Basis.constr_basis, htoP_mon]
    have hlt : ∀ i, exp p i < c i := fun i ↦ by rw [hexp_apply]; exact (p i).isLt
    split_ifs
    exact congrArg B (funext fun i ↦ Fin.ext (hexp_apply p i))
  let e : (MvPolynomial (Fin n) k ⧸ I) ≃ₗ[k] (⨂[k] i : Fin n, (Fin (c i) → k)) :=
    LinearEquiv.ofLinearMap toP fromP (LinearMap.ext hright) (LinearMap.ext hleft)
  have he_op_basis : ∀ p : Π i : Fin n, Fin (c i),
      LinearMap.mulLeft k (Ideal.Quotient.mk I (∑ i : Fin n, MvPolynomial.X i)) (fromP (B p)) =
        fromP (TauCeti.PiTensorProduct.slotSum (Fin n) (fun i ↦ deltaOp k (c i)) (B p)) := by
    intro p
    rw [LinearMap.mulLeft_apply]; simp only [fromP, Basis.constr_basis]
    rw [← map_mul (Ideal.Quotient.mk I), Finset.sum_mul, map_sum]
    have hslot : TauCeti.PiTensorProduct.slotSum (Fin n) (fun i ↦ deltaOp k (c i)) (B p) =
        ∑ i : Fin n, PiTensorProduct.tprod k
          (Function.update (fun j ↦ b j (p j)) i (deltaOp k (c i) (b i (p i)))) := by
      simp [B, Basis.piTensorProduct_apply, TauCeti.PiTensorProduct.slotSum_tprod]
    rw [hslot, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
    have hupd : PiTensorProduct.tprod k (Function.update (fun j ↦ b j (p j)) i
        (deltaOp k (c i) (b i (p i)))) =
        if hlt : (p i : ℕ) + 1 < c i then B (Function.update p i ⟨(p i : ℕ) + 1, hlt⟩) else 0 := by
      simp only [b, Pi.basisFun_apply, deltaOp_single]
      split_ifs with hlt
      · rw [Basis.piTensorProduct_apply]; congr 1; ext j; by_cases hij : j = i
        · subst hij; simp [b]
        · simp [b, hij]
      · exact (PiTensorProduct.tprod k).map_coord_zero i (Function.update_self _ _ _)
    rw [hupd]; split_ifs with hlt
    · simp only [Basis.constr_basis]
      exact congrArg (Ideal.Quotient.mk I) (congrArg (fun e ↦ MvPolynomial.monomial e (1 : k))
        (Finsupp.ext fun j ↦ by
          by_cases hij : j = i
          · subst hij; simp [hexp_apply]
          · simp [hexp_apply, hij]))
    · simp only [map_zero]
      rw [Ideal.Quotient.eq_zero_iff_mem, GradedKTModule.monomial_one_mem_monomialCIIdeal_iff]
      exact ⟨i, by
        rw [Finsupp.add_apply, Finsupp.single_eq_same, hexp_apply]; have := (p i).isLt; omega⟩
  have he_mem : ∀ (g : ℤ) (x : MvPolynomial (Fin n) k ⧸ I),
      x ∈ TauCeti.Graded.extendByZero (TauCeti.GradedAlgebra.quotientPiece
        (MvPolynomial.homogeneousSubmodule (Fin n) k) I) g →
      e x ∈ TauCeti.PiTensorProduct.totalDegreePiece (Fin n)
        (fun i ↦ deltaGrading k (c i) 0) g := by
    intro g x hx
    rcases lt_or_ge g 0 with hg | hg
    · rw [TauCeti.Graded.extendByZero_of_neg _ hg, Submodule.mem_bot] at hx
      rw [hx, map_zero]; exact Submodule.zero_mem _
    · lift g to ℕ using hg
      rw [TauCeti.Graded.extendByZero_natCast] at hx
      obtain ⟨f, hf, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff _ I).mp hx
      change φPoly f ∈ _
      refine Submodule.sum_mem _ fun p _ ↦ ?_
      by_cases hnz : f.coeff (exp p) = 0
      · rw [hnz, zero_smul]; exact Submodule.zero_mem _
      · refine Submodule.smul_mem _ _ ?_
        have hdeg_eq : (∑ i : Fin n, ((0 : ℤ) + ((p i : ℕ) : ℤ))) = (g : ℤ) := by
          have hdegα : (exp p).degree = g := by
            rw [Finsupp.degree_eq_weight_one]
            exact ((MvPolynomial.mem_homogeneousSubmodule g f).mp hf) hnz
          rw [← hdegα, Finsupp.degree_eq_sum]
          simp [hexp_apply]
        rw [← hdeg_eq]
        simpa [B, Basis.piTensorProduct_apply] using
          TauCeti.PiTensorProduct.tprod_mem_totalDegreePiece fun i ↦ by
            simpa [b] using single_mem_deltaGrading (k := k) (c i) 0 (p i)
  have he_op : ∀ x : MvPolynomial (Fin n) k ⧸ I,
      toP (LinearMap.mulLeft k (Ideal.Quotient.mk I (∑ i : Fin n, MvPolynomial.X i)) x) =
        TauCeti.PiTensorProduct.slotSum (Fin n) (fun i ↦ deltaOp k (c i)) (toP x) := by
    intro x; conv_lhs => rw [← hleft x]
    set y := toP x
    rw [← B.sum_repr y, map_sum fromP, map_sum (LinearMap.mulLeft k _), map_sum toP,
      map_sum (TauCeti.PiTensorProduct.slotSum (Fin n) fun i ↦ deltaOp k (c i))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_smul, map_smul, map_smul, map_smul, he_op_basis p, hright]
  exact { toLinearEquiv := e, map_mem_grading := fun {_ _} hx ↦ he_mem _ _ hx, map_op := he_op }

/-- The Jordan degree type of a monomial complete intersection `monomialCI k c` equals that of
`⨂ᵢ δ_{cᵢ}(0)`. -/
theorem GradedKTModule.monomialCI_jordanDegreeType_eq_piTensor (k : Type u) [Field k] {n : ℕ}
    (c : Fin n → ℕ) :
    (GradedKTModule.monomialCI k c).jordanDegreeType =
      (GradedKTModule.piTensor fun i ↦
        GradedKTModule.deltaModule k (c i) 0).jordanDegreeType :=
  (GradedKTModule.monomialCIEquivPiTensor k c).jordanDegreeType_eq

end MonomialCI

end GradedAlgebra
