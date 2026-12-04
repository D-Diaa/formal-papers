module

public import PaperLib.Optimization.ConservativeJacobian.DefinableSetValued

import PaperLib.Analysis.AnalyticOMinimality.MeasureLimits
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Definable Bouligand/Clarke Gradients and O-Minimal Stabilization

Foundational geometric and definability machinery for Bolte–Pauwels's theorem that every locally
Lipschitz function definable in an o-minimal structure `D : Real.OMinimalStructure` admits its
Clarke generalized Jacobian as a conservative Jacobian:

1. **Lebesgue nullity of empty-interior definable sets**:
   `Optimization.volume_eq_zero_of_isDefinable_interior_eq_empty`.
2. **Coordinate Bouligand/Clarke gradients and o-minimal definability**:
   `Optimization.bouligandGrad`, `Optimization.clarkeGrad`, `Optimization.clarkeMatrixJacobian`,
   `Optimization.isDefinableSetValuedMap_bouligandGrad`,
   `Optimization.isDefinableSetValuedMap_clarkeGrad`.
3. **Null-set avoidance and open-bottom definable stabilization**:
   `Optimization.bouligandGradAvoid`, `Optimization.clarkeGrad_subset_convexHull_avoid`,
   `Optimization.isDefinable_bouligandGradAvoid_on_open`,
   `Optimization.exists_box_Ioo_subset_of_definable_cover`,
   `Optimization.exists_box_Ioo_subset_of_dense_open`.
-/

@[expose] public section

open Filter Set MeasureTheory
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Optimization

/-! ### 1. Lebesgue Nullity of Empty-Interior Definable Sets -/

section DefinableNull

private lemma continuous_init {n : ℕ} :
    Continuous (Fin.init : (Fin (n + 1) → ℝ) → Fin n → ℝ) :=
  continuous_pi fun i ↦ continuous_apply i.castSucc

private lemma continuous_sub_init {n : ℕ} {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ}
    (hf_cont : ContinuousOn f B) :
    Continuous (fun z : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} ↦
      z.1 (Fin.last n) - f (Fin.init z.1)) :=
  ((continuous_apply (Fin.last n)).comp continuous_subtype_val).sub
    ((continuousOn_iff_continuous_domRestrict.1 hf_cont).comp
      (Continuous.subtype_mk (continuous_init.comp continuous_subtype_val) fun z ↦ z.2))

private lemma measurableSet_of_isSmoothCell {D : Real.OMinimalStructure} {k n : ℕ}
    {τ : Real.OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) : MeasurableSet C := by
  induction hC with
  | nil => exact MeasurableSet.univ
  | @graph n τ B f _ hf ih =>
    let U : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ B}
    have hU : MeasurableSet U := ih.preimage continuous_init.measurable
    have hS : MeasurableSet {z : U | z.1 (Fin.last n) - f (Fin.init z.1) = 0} :=
      (isClosed_singleton.preimage (continuous_sub_init hf.continuousOn)).measurableSet
    have hEq : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} =
        Subtype.val '' {z : U | z.1 (Fin.last n) - f (Fin.init z.1) = 0} := by
      ext z; simp only [mem_ofPred_eq, mem_image, Subtype.exists, U]
      exact ⟨fun ⟨hzB, hzf⟩ ↦ ⟨z, hzB, sub_eq_zero.2 hzf, rfl⟩,
        fun ⟨_, hzB, hsub, rfl⟩ ↦ ⟨hzB, sub_eq_zero.1 hsub⟩⟩
    rw [hEq]; exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.2 hS
  | @bandOpen n τ B _ ih => exact ih.preimage continuous_init.measurable
  | @bandLower n τ B f _ hf ih =>
    let U : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ B}
    have hU : MeasurableSet U := ih.preimage continuous_init.measurable
    have hS : MeasurableSet {z : U | 0 < z.1 (Fin.last n) - f (Fin.init z.1)} :=
      (isOpen_Ioi.preimage (continuous_sub_init hf.continuousOn)).measurableSet
    have hEq : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n)} =
        Subtype.val '' {z : U | 0 < z.1 (Fin.last n) - f (Fin.init z.1)} := by
      ext z; simp only [mem_ofPred_eq, mem_image, Subtype.exists, U]
      exact ⟨fun ⟨hzB, hlt⟩ ↦ ⟨z, hzB, sub_pos.2 hlt, rfl⟩,
        fun ⟨_, hzB, hlt, rfl⟩ ↦ ⟨hzB, sub_pos.1 hlt⟩⟩
    rw [hEq]; exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.2 hS
  | @bandUpper n τ B g _ hg ih =>
    let U : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ B}
    have hU : MeasurableSet U := ih.preimage continuous_init.measurable
    have hS : MeasurableSet {z : U | z.1 (Fin.last n) - g (Fin.init z.1) < 0} :=
      (isOpen_Iio.preimage (continuous_sub_init hg.continuousOn)).measurableSet
    have hEq : {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) < g (Fin.init z)} =
        Subtype.val '' {z : U | z.1 (Fin.last n) - g (Fin.init z.1) < 0} := by
      ext z; simp only [mem_ofPred_eq, mem_image, Subtype.exists, U]
      exact ⟨fun ⟨hzB, hlt⟩ ↦ ⟨z, hzB, sub_neg.2 hlt, rfl⟩,
        fun ⟨_, hzB, hlt, rfl⟩ ↦ ⟨hzB, sub_neg.1 hlt⟩⟩
    rw [hEq]; exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.2 hS
  | @bandBounded n τ B f g _ hf hg _ ih =>
    let U : Set (Fin (n + 1) → ℝ) := {z | Fin.init z ∈ B}
    have hU : MeasurableSet U := ih.preimage continuous_init.measurable
    have hS : MeasurableSet {z : U |
        0 < z.1 (Fin.last n) - f (Fin.init z.1) ∧ z.1 (Fin.last n) - g (Fin.init z.1) < 0} :=
      ((isOpen_Ioi.preimage (continuous_sub_init hf.continuousOn)).inter
        (isOpen_Iio.preimage (continuous_sub_init hg.continuousOn))).measurableSet
    have hEq : {z : Fin (n + 1) → ℝ |
        Fin.init z ∈ B ∧ f (Fin.init z) < z (Fin.last n) ∧ z (Fin.last n) < g (Fin.init z)} =
        Subtype.val '' {z : U | 0 < z.1 (Fin.last n) - f (Fin.init z.1) ∧
          z.1 (Fin.last n) - g (Fin.init z.1) < 0} := by
      ext z; simp only [mem_ofPred_eq, mem_image, Subtype.exists, U]
      exact ⟨fun ⟨hzB, h1, h2⟩ ↦ ⟨z, hzB, ⟨sub_pos.2 h1, sub_neg.2 h2⟩, rfl⟩,
        fun ⟨_, hzB, ⟨h1, h2⟩, rfl⟩ ↦ ⟨hzB, sub_pos.1 h1, sub_neg.1 h2⟩⟩
    rw [hEq]; exact (MeasurableEmbedding.subtype_coe hU).measurableSet_image.2 hS

private lemma volume_preimage_init_eq_zero {n : ℕ} {B : Set (Fin n → ℝ)}
    (hBm : MeasurableSet B) (hB0 : volume B = 0) :
    volume {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
  have he : MeasurePreserving (e.symm ∘ Prod.swap) (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)).symm.comp
      Measure.measurePreserving_swap
  have hSm : MeasurableSet {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} :=
    hBm.preimage continuous_init.measurable
  rw [← he.measure_preimage hSm.nullMeasurableSet]
  have hEq : (e.symm ∘ Prod.swap) ⁻¹' {z : Fin (n + 1) → ℝ | Fin.init z ∈ B} = B ×ˢ Set.univ := by
    ext ⟨x, t⟩
    have hsnoc : e.symm (t, x) = Fin.snoc (α := fun _ ↦ ℝ) x t := by
      change Fin.insertNth (Fin.last n) t x = Fin.snoc (α := fun _ ↦ ℝ) x t
      ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    change Fin.init (e.symm (t, x)) ∈ B ↔ x ∈ B ∧ t ∈ Set.univ
    rw [hsnoc, Fin.init_snoc]; simp
  rw [hEq, Measure.prod_prod, hB0, zero_mul]

private lemma volume_isSmoothCell_eq_zero_of_dim_lt {D : Real.OMinimalStructure} {k n : ℕ}
    {τ : Real.OMinimalStructure.CellType n} {C : Set (Fin n → ℝ)}
    (hC : D.IsSmoothCell k τ C) (hdim : τ.dim < n) : volume C = 0 := by
  induction hC with
  | nil => omega
  | @graph n τ B f hB hf _ =>
    refine Real.measure_null_of_insertNth_null (Fin.last n)
      (measurableSet_of_isSmoothCell (.graph hB hf)) fun x ↦ ?_
    have hsub : {t : ℝ | Fin.insertNth (Fin.last n) t x ∈
        {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)}} ⊆
        ({f (fun j : Fin n ↦ x j)} : Set ℝ) := fun t ht ↦ by
      have hsnoc : Fin.insertNth (Fin.last n) t x =
          Fin.snoc (α := fun _ ↦ ℝ) (fun j : Fin n ↦ x j) t := by
        ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
      change Fin.insertNth (Fin.last n) t x ∈
          {z : Fin (n + 1) → ℝ | Fin.init z ∈ B ∧ z (Fin.last n) = f (Fin.init z)} at ht
      rw [hsnoc] at ht; simpa using ht.2
    exact measure_mono_null hsub (measure_singleton _)
  | @bandOpen n τ B hB ih =>
    have hlt : τ.dim < n := Nat.lt_of_succ_lt_succ hdim
    exact volume_preimage_init_eq_zero (measurableSet_of_isSmoothCell hB) (ih hlt)
  | @bandLower n τ B f hB _ ih =>
    have hlt : τ.dim < n := Nat.lt_of_succ_lt_succ hdim
    exact measure_mono_null (fun z hz ↦ hz.1)
      (volume_preimage_init_eq_zero (measurableSet_of_isSmoothCell hB) (ih hlt))
  | @bandUpper n τ B g hB _ ih =>
    have hlt : τ.dim < n := Nat.lt_of_succ_lt_succ hdim
    exact measure_mono_null (fun z hz ↦ hz.1)
      (volume_preimage_init_eq_zero (measurableSet_of_isSmoothCell hB) (ih hlt))
  | @bandBounded n τ B f g hB _ _ _ ih =>
    have hlt : τ.dim < n := Nat.lt_of_succ_lt_succ hdim
    exact measure_mono_null (fun z hz ↦ hz.1)
      (volume_preimage_init_eq_zero (measurableSet_of_isSmoothCell hB) (ih hlt))

/-- Any `D`-definable subset `A ⊆ Fin n → ℝ` with empty interior has Lebesgue measure zero. -/
theorem volume_eq_zero_of_isDefinable_interior_eq_empty {D : Real.OMinimalStructure} {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A) (hint : interior A = ∅) : volume A = 0 := by
  classical
  obtain ⟨𝒟, h𝒟, hcompat⟩ := Real.OMinimalStructure.exists_cellPartition_zero {A} fun S hS ↦ by
    rw [Finset.mem_singleton.mp hS]; exact hA
  let 𝒟A : Finset (Set (Fin n → ℝ)) := 𝒟.filter (· ⊆ A)
  have hcov : A ⊆ ⋃ C ∈ 𝒟A, C := fun x hx ↦ by
    have hxU : x ∈ ⋃ C ∈ 𝒟, C := h𝒟.2.2 ▸ mem_univ x
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.1 hxU
    rcases hcompat C hC A (Finset.mem_singleton_self A) with hCA | hdisj
    · exact mem_iUnion₂.2 ⟨C, Finset.mem_filter.2 ⟨hC, hCA⟩, hxC⟩
    · exact False.elim (disjoint_left.1 hdisj hxC hx)
  refine measure_mono_null hcov ((measure_biUnion_null_iff 𝒟A.countable_toSet).2 fun C hC ↦ ?_)
  obtain ⟨hC𝒟, hCA⟩ := Finset.mem_filter.1 hC
  obtain ⟨τ, hCcell⟩ := h𝒟.1 C hC𝒟
  have hlt : τ.dim < n := lt_of_le_of_ne τ.dim_le fun heq ↦ by
    have hCo : IsOpen C := hCcell.isOpen_of_dim_eq heq
    obtain ⟨x₀, hx₀⟩ := hCcell.nonempty
    have hxint : x₀ ∈ interior A := interior_maximal hCA hCo hx₀
    rw [hint] at hxint; exact hxint
  exact volume_isSmoothCell_eq_zero_of_dim_lt hCcell hlt

end DefinableNull

/-! ### 2. Coordinate Bouligand/Clarke Gradients and O-Minimal Definability -/

section CoordinateClarke

/-- Coordinate-vector representation of a continuous linear functional on `Fin n → ℝ`. -/
noncomputable def clmToPi {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) : Fin n → ℝ :=
  fun i ↦ L (Pi.single i 1)

/-- Definitional unfolding of `Optimization.clmToPi`. -/
lemma clmToPi_def {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    clmToPi L = fun i ↦ L (Pi.single i 1) := rfl

/-- Coordinate evaluation of `Optimization.clmToPi`. -/
@[simp, grind =]
lemma clmToPi_apply {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) (i : Fin n) :
    clmToPi L i = L (Pi.single i 1) := rfl

/-- Continuous linear functional on `Fin n → ℝ` induced by a coordinate vector `v : Fin n → ℝ`. -/
noncomputable def piToCLM {n : ℕ} (v : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] ℝ :=
  ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i

/-- Definitional unfolding of `Optimization.piToCLM`. -/
lemma piToCLM_def {n : ℕ} (v : Fin n → ℝ) :
    piToCLM v =
      ∑ i : Fin n, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := rfl

@[simp, grind =]
lemma piToCLM_apply {n : ℕ} (v h : Fin n → ℝ) : piToCLM v h = v ⬝ᵥ h := by
  simp [piToCLM, dotProduct]

lemma piToCLM_clmToPi {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) : piToCLM (clmToPi L) = L := by
  ext h
  have hh : h = ∑ i : Fin n, h i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [piToCLM_apply]
  conv_rhs => rw [hh, map_sum]
  simp only [map_smul, smul_eq_mul, clmToPi, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

lemma clmToPi_piToCLM {n : ℕ} (v : Fin n → ℝ) : clmToPi (piToCLM v) = v := by
  ext i; rw [clmToPi, piToCLM_apply]; simp [dotProduct, Pi.single_apply]

/-- Continuous linear equivalence between `((Fin n → ℝ) →L[ℝ] ℝ)` and `Fin n → ℝ`. -/
noncomputable def clmToPiCLE (n : ℕ) : ((Fin n → ℝ) →L[ℝ] ℝ) ≃L[ℝ] (Fin n → ℝ) where
  toFun := clmToPi
  invFun := piToCLM
  map_add' _ _ := by ext i; simp [clmToPi]
  map_smul' _ _ := by ext i; simp [clmToPi]
  left_inv := piToCLM_clmToPi
  right_inv := clmToPi_piToCLM
  continuous_toFun :=
    continuous_pi fun i ↦ (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous
  continuous_invFun := by
    have h : (piToCLM : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)) =
        fun v ↦ ∑ i : Fin n, v i • ContinuousLinearMap.proj i := rfl
    rw [h]
    exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const

/-- Coordinate-vector Bouligand limiting gradient of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def bouligandGrad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    Set (Fin n → ℝ) :=
  {v | piToCLM v ∈ VariationalAnalysis.bouligandJacobian f x}

/-- Definitional unfolding of `Optimization.bouligandGrad`. -/
lemma bouligandGrad_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    bouligandGrad f x = {v | piToCLM v ∈ VariationalAnalysis.bouligandJacobian f x} := rfl

/-- Membership characterization of `Optimization.bouligandGrad`. -/
@[simp, grind =]
lemma mem_bouligandGrad_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ} :
    v ∈ bouligandGrad f x ↔ piToCLM v ∈ VariationalAnalysis.bouligandJacobian f x :=
  Iff.rfl

/-- Coordinate-vector Clarke generalized gradient of `f : (Fin n → ℝ) → ℝ` at `x`. -/
noncomputable def clarkeGrad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {v | piToCLM v ∈ VariationalAnalysis.clarkeJacobian f x}

/-- Definitional unfolding of `Optimization.clarkeGrad`. -/
lemma clarkeGrad_def {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    clarkeGrad f x = {v | piToCLM v ∈ VariationalAnalysis.clarkeJacobian f x} := rfl

/-- Membership characterization of `Optimization.clarkeGrad`. -/
@[simp, grind =]
lemma mem_clarkeGrad_iff {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ} :
    v ∈ clarkeGrad f x ↔ piToCLM v ∈ VariationalAnalysis.clarkeJacobian f x :=
  Iff.rfl

/-- Matrix representation of the Clarke generalized Jacobian of
`φ : (Fin n → ℝ) → (Fin m → ℝ)`. -/
noncomputable def clarkeMatrixJacobian {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ))
    (x : Fin n → ℝ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {A | (Matrix.toLin' A).toContinuousLinearMap ∈ VariationalAnalysis.clarkeJacobian φ x}

/-- Definitional unfolding of `Optimization.clarkeMatrixJacobian`. -/
lemma clarkeMatrixJacobian_def {n m : ℕ} (φ : (Fin n → ℝ) → (Fin m → ℝ)) (x : Fin n → ℝ) :
    clarkeMatrixJacobian φ x =
      {A | (Matrix.toLin' A).toContinuousLinearMap ∈ VariationalAnalysis.clarkeJacobian φ x} := rfl

/-- Membership characterization of `Optimization.clarkeMatrixJacobian`. -/
@[simp, grind =]
lemma mem_clarkeMatrixJacobian_iff {n m : ℕ} {φ : (Fin n → ℝ) → (Fin m → ℝ)}
    {x : Fin n → ℝ} {A : Matrix (Fin m) (Fin n) ℝ} :
    A ∈ clarkeMatrixJacobian φ x ↔
      (Matrix.toLin' A).toContinuousLinearMap ∈ VariationalAnalysis.clarkeJacobian φ x :=
  Iff.rfl

lemma clarkeGrad_eq_convexHull_bouligandGrad {n : ℕ} (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    clarkeGrad f x = convexHull ℝ (bouligandGrad f x) := by
  let e := (clmToPiCLE n).toLinearMap
  have h1 : bouligandGrad f x = e '' VariationalAnalysis.bouligandJacobian f x := by
    ext v; simp only [mem_bouligandGrad_iff, mem_image]
    exact ⟨fun hv ↦ ⟨piToCLM v, hv, clmToPi_piToCLM v⟩,
      fun ⟨L, hL, hLv⟩ ↦ by rwa [← hLv, show piToCLM (e L) = L from piToCLM_clmToPi L]⟩
  have h2 : clarkeGrad f x = e '' VariationalAnalysis.clarkeJacobian f x := by
    ext v; simp only [mem_clarkeGrad_iff, mem_image]
    exact ⟨fun hv ↦ ⟨piToCLM v, hv, clmToPi_piToCLM v⟩,
      fun ⟨L, hL, hLv⟩ ↦ by rwa [← hLv, show piToCLM (e L) = L from piToCLM_clmToPi L]⟩
  rw [h1, h2, VariationalAnalysis.clarkeJacobian_def, e.image_convexHull]

/-- Finite sums over `Fin k` of `D`-definable functions on `U` are `D`-definable on `U`. -/
lemma isDefinableFun_sum_fin {D : Real.OMinimalStructure} {n k : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) {g : Fin k → (Fin n → ℝ) → ℝ}
    (hg : ∀ i : Fin k, D.IsDefinableFun U (g i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i : Fin k, g i x) := by
  induction k with
  | zero => exact (Real.OMinimalStructure.IsDefinableFun.const hU 0).congr fun _ _ ↦ by simp
  | succ k ih =>
    exact ((ih fun i ↦ hg i.castSucc).add (hg (Fin.last k))).congr fun x _ ↦ by
      dsimp only; rw [Fin.sum_univ_castSucc]

private lemma hasFDerivAt_piToCLM_iff_cube {n : ℕ} {f : (Fin n → ℝ) → ℝ} {y v : Fin n → ℝ} :
    HasFDerivAt f (piToCLM v) y ↔
      ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Fin n → ℝ, (∀ i : Fin n, |h i| < δ) →
        |f (y + h) - f y - ∑ i : Fin n, v i * h i| ≤ η * ∑ i : Fin n, |h i| := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  constructor
  · intro ho η hη
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (ho hη)
    refine ⟨δ, hδ, fun h hh ↦ ?_⟩
    have hmem : h ∈ Metric.ball (0 : Fin n → ℝ) δ := by
      rw [Metric.mem_ball, dist_pi_lt_iff hδ]
      intro i; simpa [Real.dist_eq] using hh i
    have hle : ‖f (y + h) - f y - piToCLM v h‖ ≤ η * ‖h‖ := hball hmem
    rw [Real.norm_eq_abs, piToCLM_apply] at hle
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ hη.le)
    exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ abs_nonneg (h j))).2 fun i ↦ by
      rw [Real.norm_eq_abs]; exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (h j))
        (Finset.mem_univ i)
  · intro hcube η hη
    have hη' : 0 < η / ((n : ℝ) + 1) := div_pos hη (by positivity)
    obtain ⟨δ, hδ, hbd⟩ := hcube (η / ((n : ℝ) + 1)) hη'
    refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : Fin n → ℝ) hδ) fun h hh ↦ ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hδ] at hh
    have hsub := hbd h fun i ↦ by simpa [Real.dist_eq] using hh i
    change ‖f (y + h) - f y - piToCLM v h‖ ≤ η * ‖h‖
    rw [Real.norm_eq_abs, piToCLM_apply]
    have hsum_le : ∑ i : Fin n, |h i| ≤ ((n : ℝ) + 1) * ‖h‖ := by
      calc
        ∑ i : Fin n, |h i| ≤ ∑ _ : Fin n, ‖h‖ :=
          Finset.sum_le_sum fun i _ ↦ by simpa [Real.norm_eq_abs] using norm_le_pi_norm h i
        _ = (n : ℝ) * ‖h‖ := by simp
        _ ≤ ((n : ℝ) + 1) * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    calc
      |f (y + h) - f y - v ⬝ᵥ h| = |f (y + h) - f y - ∑ i : Fin n, v i * h i| := rfl
      _ ≤ (η / ((n : ℝ) + 1)) * ∑ i : Fin n, |h i| := hsub
      _ ≤ (η / ((n : ℝ) + 1)) * (((n : ℝ) + 1) * ‖h‖) :=
          mul_le_mul_of_nonneg_left hsum_le hη'.le
      _ = η * ‖h‖ := by rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]

@[simp] private lemma clmToPiCLE_apply {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ) :
    clmToPiCLE n L = clmToPi L := rfl

@[simp] private lemma clmToPiCLE_symm_apply {n : ℕ} (v : Fin n → ℝ) :
    (clmToPiCLE n).symm v = piToCLM v := rfl

private lemma mem_bouligandGrad_iff_cube {n : ℕ} {f : (Fin n → ℝ) → ℝ} {x v : Fin n → ℝ} :
    v ∈ bouligandGrad f x ↔
      ∀ ε : ℝ, 0 < ε → ∃ y : Fin n → ℝ, ∃ w : Fin n → ℝ,
        (∀ i : Fin n, |y i - x i| < ε) ∧ HasFDerivAt f (piToCLM w) y ∧
        (∀ i : Fin n, |w i - v i| < ε) := by
  constructor
  · rintro ⟨u, hux, hud, huf⟩ ε hε
    have huf' : Tendsto (fun k ↦ clmToPi (fderiv ℝ f (u k))) atTop (𝓝 v) := by
      simpa [Function.comp_def, clmToPi_piToCLM] using
        ((clmToPiCLE n).continuous.tendsto (piToCLM v)).comp huf
    have hx_ball : ∀ᶠ k in atTop, ∀ i : Fin n, |u k i - x i| < ε := by
      filter_upwards [hux (Metric.ball_mem_nhds x hε)] with k hk i
      have := norm_le_pi_norm (u k - x) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    have hv_ball : ∀ᶠ k in atTop, ∀ i : Fin n, |clmToPi (fderiv ℝ f (u k)) i - v i| < ε := by
      filter_upwards [huf' (Metric.ball_mem_nhds v hε)] with k hk i
      have := norm_le_pi_norm (clmToPi (fderiv ℝ f (u k)) - v) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    obtain ⟨k, hk1, hk2⟩ := (hx_ball.and hv_ball).exists
    refine ⟨u k, clmToPi (fderiv ℝ f (u k)), hk1, ?_, hk2⟩
    rw [piToCLM_clmToPi]; exact (hud k).hasFDerivAt
  · intro h
    choose y w hy_dist hw_fd hw_dist using fun k : ℕ ↦ h ((k : ℝ) + 1)⁻¹ (by positivity)
    have htend : ∀ (a : ℕ → Fin n → ℝ) (a₀ : Fin n → ℝ),
        (∀ k i, |a k i - a₀ i| < ((k : ℝ) + 1)⁻¹) → Tendsto a atTop (𝓝 a₀) := by
      intro a a₀ ha; rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      calc
        dist (a k i) (a₀ i) = |a k i - a₀ i| := Real.dist_eq _ _
        _ < ((k : ℝ) + 1)⁻¹ := ha k i
        _ ≤ ((N : ℝ) + 1)⁻¹ := hle
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    refine ⟨y, htend y x hy_dist, fun k ↦ (hw_fd k).differentiableAt, ?_⟩
    have hfderiv_eq : (fun k ↦ fderiv ℝ f (y k)) = fun k ↦ piToCLM (w k) :=
      funext fun k ↦ (hw_fd k).fderiv
    rw [hfderiv_eq]
    simpa [Function.comp_def] using
      ((clmToPiCLE n).symm.continuous.tendsto v).comp (htend w v hw_dist)

/-- Definability of the Fréchet-differentiability graph of a `D`-definable scalar function. -/
lemma isDefinable_hasFDerivAt_graph {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) :
    D.IsDefinable {z : Fin (n + n) → ℝ |
      HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight z))
        (Real.OMinimalStructure.splitLeft z)} := by
  have hU : D.IsDefinable (Set.univ : Set (Fin (((n + n + 1) + 1) + n) → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D (((n + n + 1) + 1) + n)
  let iy : Fin n → Fin (((n + n + 1) + 1) + n) :=
    fun i ↦ Fin.castAdd n (Fin.castSucc (Fin.castSucc (Fin.castAdd n i)))
  let iv : Fin n → Fin (((n + n + 1) + 1) + n) :=
    fun i ↦ Fin.castAdd n (Fin.castSucc (Fin.castSucc (Fin.natAdd n i)))
  let iη : Fin (((n + n + 1) + 1) + n) := Fin.castAdd n (Fin.castSucc (Fin.last (n + n)))
  let iδ : Fin (((n + n + 1) + 1) + n) := Fin.castAdd n (Fin.last (n + n + 1))
  let ih : Fin n → Fin (((n + n + 1) + 1) + n) := fun i ↦ Fin.natAdd ((n + n + 1) + 1) i
  let qy : (Fin (((n + n + 1) + 1) + n) → ℝ) → (Fin n → ℝ) := fun q i ↦ q (iy i)
  let qv : (Fin (((n + n + 1) + 1) + n) → ℝ) → (Fin n → ℝ) := fun q i ↦ q (iv i)
  let qη : (Fin (((n + n + 1) + 1) + n) → ℝ) → ℝ := fun q ↦ q iη
  let qh : (Fin (((n + n + 1) + 1) + n) → ℝ) → (Fin n → ℝ) := fun q i ↦ q (ih i)
  have hqy_map : D.IsDefinableMap Set.univ qy :=
    ⟨hU, fun i ↦ Real.OMinimalStructure.IsDefinableFun.proj hU (iy i)⟩
  have hqyh_map : D.IsDefinableMap Set.univ (fun q ↦ qy q + qh q) :=
    ⟨hU, fun i ↦ (Real.OMinimalStructure.IsDefinableFun.proj hU (iy i)).add
      (Real.OMinimalStructure.IsDefinableFun.proj hU (ih i))⟩
  have hfyh : D.IsDefinableFun Set.univ (fun q ↦ f (qy q + qh q)) :=
    hf.comp_map hqyh_map (mapsTo_univ _ _)
  have hfy : D.IsDefinableFun Set.univ (fun q ↦ f (qy q)) :=
    hf.comp_map hqy_map (mapsTo_univ _ _)
  have hlin : D.IsDefinableFun Set.univ (fun q ↦ ∑ i : Fin n, qv q i * qh q i) :=
    isDefinableFun_sum_fin hU fun i ↦
      (Real.OMinimalStructure.IsDefinableFun.proj hU (iv i)).mul
        (Real.OMinimalStructure.IsDefinableFun.proj hU (ih i))
  have hlhs : D.IsDefinableFun Set.univ
      (fun q ↦ |f (qy q + qh q) - f (qy q) - ∑ i : Fin n, qv q i * qh q i|) :=
    ((hfyh.sub hfy).sub hlin).abs
  have hrhs : D.IsDefinableFun Set.univ (fun q ↦ qη q * ∑ i : Fin n, |qh q i|) :=
    (Real.OMinimalStructure.IsDefinableFun.proj hU iη).mul
      (isDefinableFun_sum_fin hU fun i ↦
        (Real.OMinimalStructure.IsDefinableFun.proj hU (ih i)).abs)
  have hineq : D.IsDefinable {q : Fin (((n + n + 1) + 1) + n) → ℝ |
      |f (qy q + qh q) - f (qy q) - ∑ i : Fin n, qv q i * qh q i| ≤
        qη q * ∑ i : Fin n, |qh q i|} :=
    (Real.OMinimalStructure.IsDefinable.le_fun hlhs hrhs).of_eq
      (by ext q; simp only [mem_ofPred_eq, mem_univ, true_and])
  have hcube_i : ∀ i : Fin n, D.IsDefinable
      {q : Fin (((n + n + 1) + 1) + n) → ℝ | |qh q i| < q iδ} := fun i ↦
    (Real.OMinimalStructure.IsDefinable.lt_fun
      ((Real.OMinimalStructure.IsDefinableFun.proj hU (ih i)).abs)
      (Real.OMinimalStructure.IsDefinableFun.proj hU iδ)).of_eq
      (by ext q; simp only [mem_ofPred_eq, mem_univ, true_and, qh])
  have hcube : D.IsDefinable {q : Fin (((n + n + 1) + 1) + n) → ℝ |
      ∀ i : Fin n, |qh q i| < q iδ} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin hcube_i).of_eq
      (by ext q; simp only [mem_iInter, mem_ofPred_eq])
  have hall_h : D.IsDefinable {u₂ : Fin ((n + n + 1) + 1) → ℝ |
      ∀ h : Fin n → ℝ, (∀ i : Fin n, |h i| < u₂ (Fin.last (n + n + 1))) →
        |f ((fun i ↦ u₂ (Fin.castSucc (Fin.castSucc (Fin.castAdd n i)))) + h) -
          f (fun i ↦ u₂ (Fin.castSucc (Fin.castSucc (Fin.castAdd n i)))) -
          ∑ i : Fin n, u₂ (Fin.castSucc (Fin.castSucc (Fin.natAdd n i))) * h i| ≤
          u₂ (Fin.castSucc (Fin.last (n + n))) * ∑ i : Fin n, |h i|} := by
    refine (hcube.compl.union hineq).forall_append.of_eq (Set.ext fun u₂ ↦ ?_)
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, or_iff_not_imp_left, not_not,
      qy, qv, qη, qh, iy, iv, iη, iδ, ih]
    refine forall_congr' fun h ↦ ?_
    simp only [Fin.append_left, Fin.append_right]
  have hex_δ :=
    ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (n + n + 1))).inter
      hall_h).exists_snoc
  have hall_η :=
    ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (n + n))).compl.union
      hex_δ).forall_snoc
  refine hall_η.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, or_iff_not_imp_left, not_not,
    Fin.snoc_last, Fin.snoc_castSucc]
  rw [hasFDerivAt_piToCLM_iff_cube]; rfl

/-- For any `D`-definable scalar function `f : (Fin n → ℝ) → ℝ`, its coordinate Bouligand
limiting gradient `bouligandGrad f` is `D`-definable as a set-valued map. -/
theorem isDefinableSetValuedMap_bouligandGrad {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) :
    IsDefinableSetValuedMap D (bouligandGrad f) := by
  rw [isDefinableSetValuedMap_iff]
  have hU : D.IsDefinable (Set.univ : Set (Fin ((n + n + 1) + (n + n)) → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D ((n + n + 1) + (n + n))
  let ix : Fin n → Fin ((n + n + 1) + (n + n)) :=
    fun i ↦ Fin.castAdd (n + n) (Fin.castSucc (Fin.castAdd n i))
  let iv : Fin n → Fin ((n + n + 1) + (n + n)) :=
    fun i ↦ Fin.castAdd (n + n) (Fin.castSucc (Fin.natAdd n i))
  let iε : Fin ((n + n + 1) + (n + n)) := Fin.castAdd (n + n) (Fin.last (n + n))
  let iy : Fin n → Fin ((n + n + 1) + (n + n)) := fun i ↦ Fin.natAdd (n + n + 1) (Fin.castAdd n i)
  let iw : Fin n → Fin ((n + n + 1) + (n + n)) := fun i ↦ Fin.natAdd (n + n + 1) (Fin.natAdd n i)
  let σyw : Fin (n + n) → Fin ((n + n + 1) + (n + n)) := Fin.addCases iy iw
  have hfd : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ |
      HasFDerivAt f (piToCLM (fun i ↦ q (iw i))) (fun i ↦ q (iy i))} := by
    refine ((isDefinable_hasFDerivAt_graph hf).preimage_coord σyw).of_eq (Set.ext fun q ↦ ?_)
    have hL : Real.OMinimalStructure.splitLeft (q ∘ σyw) = fun i ↦ q (iy i) := by
      ext i; change q (Fin.addCases iy iw (Fin.castAdd n i)) = q (iy i)
      rw [Fin.addCases_left]
    have hR : Real.OMinimalStructure.splitRight (q ∘ σyw) = fun i ↦ q (iw i) := by
      ext i; change q (Fin.addCases iy iw (Fin.natAdd n i)) = q (iw i)
      rw [Fin.addCases_right]
    change HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight (q ∘ σyw)))
        (Real.OMinimalStructure.splitLeft (q ∘ σyw)) ↔ _
    rw [hL, hR]; rfl
  have hyx_i : ∀ i : Fin n, D.IsDefinable
      {q : Fin ((n + n + 1) + (n + n)) → ℝ | |q (iy i) - q (ix i)| < q iε} :=
    fun i ↦ (Real.OMinimalStructure.IsDefinable.lt_fun
      ((Real.OMinimalStructure.IsDefinableFun.proj hU (iy i)).sub
        (Real.OMinimalStructure.IsDefinableFun.proj hU (ix i))).abs
      (Real.OMinimalStructure.IsDefinableFun.proj hU iε)).of_eq
      (by ext q; simp only [mem_ofPred_eq, mem_univ, true_and])
  have hyx : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ |
      ∀ i : Fin n, |q (iy i) - q (ix i)| < q iε} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin hyx_i).of_eq
      (by ext q; simp only [mem_iInter, mem_ofPred_eq])
  have hwv_i : ∀ i : Fin n, D.IsDefinable
      {q : Fin ((n + n + 1) + (n + n)) → ℝ | |q (iw i) - q (iv i)| < q iε} :=
    fun i ↦ (Real.OMinimalStructure.IsDefinable.lt_fun
      ((Real.OMinimalStructure.IsDefinableFun.proj hU (iw i)).sub
        (Real.OMinimalStructure.IsDefinableFun.proj hU (iv i))).abs
      (Real.OMinimalStructure.IsDefinableFun.proj hU iε)).of_eq
      (by ext q; simp only [mem_ofPred_eq, mem_univ, true_and])
  have hwv : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ |
      ∀ i : Fin n, |q (iw i) - q (iv i)| < q iε} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin hwv_i).of_eq
      (by ext q; simp only [mem_iInter, mem_ofPred_eq])
  have hex_yw := (hyx.inter (hfd.inter hwv)).exists_append
  have himp :=
    ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (n + n))).compl.union
      hex_yw).forall_snoc
  refine himp.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, or_iff_not_imp_left, not_not,
    Fin.snoc_last]
  have hrew : ∀ (ε : ℝ) (p : Fin (n + n) → ℝ),
      ((∀ i : Fin n, |Fin.append (Fin.snoc z ε) p (iy i) - Fin.append (Fin.snoc z ε) p (ix i)| <
          Fin.append (Fin.snoc z ε) p iε) ∧
        HasFDerivAt f (piToCLM (fun i ↦ Fin.append (Fin.snoc z ε) p (iw i)))
          (fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) ∧
        ∀ i : Fin n, |Fin.append (Fin.snoc z ε) p (iw i) - Fin.append (Fin.snoc z ε) p (iv i)| <
          Fin.append (Fin.snoc z ε) p iε) ↔
      ((∀ i : Fin n, |Real.OMinimalStructure.splitLeft p i -
          Real.OMinimalStructure.splitLeft z i| < ε) ∧
        HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight p))
          (Real.OMinimalStructure.splitLeft p) ∧
        ∀ i : Fin n, |Real.OMinimalStructure.splitRight p i -
          Real.OMinimalStructure.splitRight z i| < ε) := fun ε p ↦ by
    have hay : (fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) = Real.OMinimalStructure.splitLeft p :=
      funext fun _ ↦ Fin.append_right ..
    have haw : (fun i ↦ Fin.append (Fin.snoc z ε) p (iw i)) = Real.OMinimalStructure.splitRight p :=
      funext fun _ ↦ Fin.append_right ..
    have hay_pt : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (iy i) =
        Real.OMinimalStructure.splitLeft p i := fun _ ↦ Fin.append_right ..
    have haw_pt : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (iw i) =
        Real.OMinimalStructure.splitRight p i := fun _ ↦ Fin.append_right ..
    have hax : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (ix i) =
        Real.OMinimalStructure.splitLeft z i := fun i ↦ by
      rw [Fin.append_left]; exact Fin.snoc_castSucc _ _ (Fin.castAdd n i)
    have hav : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (iv i) =
        Real.OMinimalStructure.splitRight z i := fun i ↦ by
      rw [Fin.append_left]; exact Fin.snoc_castSucc _ _ (Fin.natAdd n i)
    have haε : Fin.append (Fin.snoc z ε) p iε = ε := by
      rw [Fin.append_left]; exact Fin.snoc_last ..
    rw [hay, haw, haε]; simp_rw [hay_pt, haw_pt, hax, hav]
  rw [mem_bouligandGrad_iff_cube]
  refine forall₂_congr fun ε _ ↦ (exists_congr fun p ↦ hrew ε p).trans ?_
  exact ⟨fun ⟨p, hp⟩ ↦ ⟨Real.OMinimalStructure.splitLeft p,
    Real.OMinimalStructure.splitRight p, hp⟩,
    fun ⟨y, w, h⟩ ↦ ⟨Fin.append y w, by simpa using h⟩⟩

/-- For any `D`-definable scalar function `f : (Fin n → ℝ) → ℝ`, its coordinate Clarke
generalized gradient `clarkeGrad f` is `D`-definable as a set-valued map. -/
theorem isDefinableSetValuedMap_clarkeGrad {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} (hf : D.IsDefinableFun Set.univ f) :
    IsDefinableSetValuedMap D (clarkeGrad f) := by
  have heq : clarkeGrad f = fun x ↦ convexHull ℝ (bouligandGrad f x) :=
    funext (clarkeGrad_eq_convexHull_bouligandGrad f)
  rw [heq]
  exact (isDefinableSetValuedMap_bouligandGrad hf).convexHull

end CoordinateClarke

/-! ### 3. Avoiding Null Sets and Open-Bottom Definable Stabilization -/

section AvoidAndStabilize

private lemma diff_div_le_of_ae_fderiv_le_open {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {W : Set (Fin n → ℝ)} (hW_null : volume (Set.univ \ W) = 0) {K : ℝ≥0}
    {x v : Fin n → ℝ} {r α : ℝ} (hr : 0 < r)
    (hf : LipschitzOnWith K f (Metric.ball x (2 * r)))
    (hderiv_le : ∀ z ∈ Metric.ball x (2 * r), z ∈ W → DifferentiableAt ℝ f z →
      fderiv ℝ f z v ≤ α)
    {y : Fin n → ℝ} (hy : y ∈ Metric.ball x r) {t : ℝ} (ht : 0 < t) (htv : t * ‖v‖ < r) :
    (f (y + t • v) - f y) / t ≤ α := by
  have hnd_null : volume {z ∈ Metric.ball x (2 * r) | ¬ DifferentiableAt ℝ f z} = 0 := by
    rw [show {z ∈ Metric.ball x (2 * r) | ¬ DifferentiableAt ℝ f z} =
        {z | ¬ (z ∈ Metric.ball x (2 * r) → DifferentiableAt ℝ f z)} by ext; simp]
    exact ae_iff.1 (LocallyLipschitzOn.ae_differentiableAt_of_mem (μ := volume)
      (fun _ hz ↦ ⟨K, Metric.ball x (2 * r),
        nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hz), hf⟩) Metric.isOpen_ball)
  obtain ⟨T, hNT, hT_meas, hT_null⟩ :=
    exists_measurable_superset_of_null (measure_union_null hW_null hnd_null)
  have hA : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.1 + p.2 • v ∈ T} :=
    hT_meas.preimage (continuous_fst.add (continuous_snd.smul continuous_const)).measurable
  have hprod : (volume.prod (volume.restrict (Icc 0 t)))
      {p : (Fin n → ℝ) × ℝ | p.1 + p.2 • v ∈ T} = 0 := by
    rw [Measure.prod_apply_symm hA]
    have hz (s : ℝ) : volume ((fun w : Fin n → ℝ ↦ (w, s)) ⁻¹'
        {p : (Fin n → ℝ) × ℝ | p.1 + p.2 • v ∈ T}) = 0 := by
      change volume ((fun w : Fin n → ℝ ↦ w + s • v) ⁻¹' T) = 0
      rw [measure_preimage_add_right, hT_null]
    simp_rw [hz]; simp
  have hae : ∀ᵐ w ∂(volume : Measure (Fin n → ℝ)),
      ∀ᵐ s ∂(volume.restrict (Icc 0 t)), w + s • v ∉ T :=
    Measure.ae_ae_of_ae_prod (ae_iff.2 (by
      rw [show {p : (Fin n → ℝ) × ℝ | ¬ p.1 + p.2 • v ∉ T} =
        {p : (Fin n → ℝ) × ℝ | p.1 + p.2 • v ∈ T} by ext; simp]
      exact hprod))
  choose w hw_mem hw_good using fun k : ℕ ↦
    (Measure.dense_of_ae hae).inter_open_nonempty _
      (Metric.isOpen_ball.inter Metric.isOpen_ball)
      ⟨y, Metric.mem_ball_self (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹), hy⟩
  have hstep {z : Fin n → ℝ} {s : ℝ} (hz : z ∈ Metric.ball x r) (hs : s ∈ Icc 0 t) :
      z + s • v ∈ Metric.ball x (2 * r) := by
    rw [Metric.mem_ball]
    have h1 : dist (z + s • v) z = s * ‖v‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hs.1]
    linarith [dist_triangle (z + s • v) z x, Metric.mem_ball.1 hz,
      mul_le_mul_of_nonneg_right hs.2 (norm_nonneg v)]
  have hw_bound (k : ℕ) : f (w k + t • v) - f (w k) ≤ t * α := by
    let g : ℝ → ℝ := f ∘ fun s ↦ w k + s • v
    have hline : LipschitzOnWith ‖v‖₊ (fun s : ℝ ↦ w k + s • v) (uIcc 0 t) :=
      lipschitzOnWith_iff_dist_le_mul.2 fun _ _ _ _ ↦ by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.dist_eq,
          Real.norm_eq_abs, coe_nnNorm, mul_comm]
    have hg := (hf.comp hline fun s hs ↦
      hstep (hw_mem k).2 (uIcc_of_le ht.le ▸ hs)).absolutelyContinuousOnInterval
    rw [show f (w k + t • v) - f (w k) = g t - g 0 by simp [g], ← hg.integral_deriv_eq_sub,
      show t * α = ∫ _ in (0 : ℝ)..t, α by simp]
    refine intervalIntegral.integral_mono_ae_restrict ht.le hg.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, hw_good k] with s hs hnotT
    have hsb := hstep (hw_mem k).2 hs
    have hd : DifferentiableAt ℝ f (w k + s • v) :=
      by_contra fun h ↦ hnotT (hNT (.inr ⟨hsb, h⟩))
    have hw_in : w k + s • v ∈ W := by
      by_contra hnw; exact hnotT (hNT (.inl ⟨trivial, hnw⟩))
    have hlin_d : HasDerivAt (fun s : ℝ ↦ w k + s • v) v s := by
      simpa using ((hasDerivAt_id s).smul_const v).const_add (w k)
    exact (hd.hasFDerivAt.comp_hasDerivAt s hlin_d).deriv ▸ hderiv_le _ hsb hw_in hd
  have hw_t : Tendsto w atTop (𝓝 y) := by
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (Metric.mem_ball.1 (hw_mem k).1).le) ?_
    simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact (div_le_iff₀ ht).2 (mul_comm t α ▸ le_of_tendsto
    (((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
      (hstep hy ⟨ht.le, le_rfl⟩))).tendsto.comp (hw_t.add tendsto_const_nhds)).sub
      ((hf.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith) hy))).tendsto.comp hw_t)) (.of_forall hw_bound))

/-- Bouligand limiting gradients computed along sequences inside a given subset `W`. -/
def bouligandGradAvoid {n : ℕ} (f : (Fin n → ℝ) → ℝ) (W : Set (Fin n → ℝ))
    (x : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {g | ∃ u : ℕ → Fin n → ℝ, Tendsto u atTop (𝓝 x) ∧
    (∀ k, u k ∈ W ∧ DifferentiableAt ℝ f (u k)) ∧
    Tendsto (fun k ↦ clmToPi (fderiv ℝ f (u k))) atTop (𝓝 g)}

/-- When `Set.univ \ W` has Lebesgue measure zero and `f` is locally Lipschitz, `clarkeGrad f x`
is contained in the convex hull of `bouligandGradAvoid f W x`. -/
lemma clarkeGrad_subset_convexHull_avoid {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    {W : Set (Fin n → ℝ)} (hW_null : volume (Set.univ \ W) = 0)
    (hf : LocallyLipschitz f) (x : Fin n → ℝ) :
    clarkeGrad f x ⊆ convexHull ℝ (bouligandGradAvoid f W x) := by
  obtain ⟨K, U, hU, hlip⟩ := hf x
  let B : Set ((Fin n → ℝ) →L[ℝ] ℝ) := {L | clmToPi L ∈ bouligandGradAvoid f W x}
  have hB_sub : B ⊆ Metric.closedBall 0 (K : ℝ) := by
    rintro L ⟨u, hux, hud, huf⟩
    have hLlim : Tendsto (fun k ↦ fderiv ℝ f (u k)) atTop (𝓝 L) := by
      simpa [Function.comp_def, piToCLM_clmToPi] using
        ((clmToPiCLE n).symm.continuous.tendsto (clmToPi L)).comp huf
    rw [Metric.mem_closedBall, dist_zero_right]
    exact le_of_tendsto hLlim.norm ((hux.eventually (interior_mem_nhds.2 hU)).mono fun k hk ↦
      norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.1 hk) hlip)
  have hB_closed : IsClosed B := by
    refine isSeqClosed_iff_isClosed.1 fun Ls L hLs hL ↦ ?_
    choose y hy using fun k : ℕ ↦
      show ∃ y : Fin n → ℝ, (y ∈ W ∧ DifferentiableAt ℝ f y) ∧
        dist y x < ((k : ℝ) + 1)⁻¹ ∧ dist (clmToPi (fderiv ℝ f y)) (clmToPi (Ls k)) <
          ((k : ℝ) + 1)⁻¹ by
        obtain ⟨u, hux, hud, huf⟩ := hLs k
        have h1 := hux.eventually
          (Metric.ball_mem_nhds x (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
        have h2 : ∀ᶠ m in atTop, clmToPi (fderiv ℝ f (u m)) ∈
            Metric.ball (clmToPi (Ls k)) ((k : ℝ) + 1)⁻¹ :=
          huf.eventually (Metric.ball_mem_nhds (clmToPi (Ls k))
            (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))
        obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
        exact ⟨u m, hud m, Metric.mem_ball.1 hm1, Metric.mem_ball.1 hm2⟩
    refine ⟨y, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (hy k).2.1.le)
        (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))),
      fun k ↦ (hy k).1, ?_⟩
    have hLs_lim : Tendsto (fun k ↦ clmToPi (Ls k)) atTop (𝓝 (clmToPi L)) :=
      ((clmToPiCLE n).continuous.tendsto L).comp hL
    refine tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (clmToPi (fderiv ℝ f (y k))) (clmToPi (Ls k)) (clmToPi L)).trans
        (add_le_add (hy k).2.2.le le_rfl)) ?_
    simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).add
      (tendsto_iff_dist_tendsto_zero.1 hLs_lim)
  have hB_cpt : IsCompact B := (isCompact_closedBall 0 (K : ℝ)).of_isClosed_subset hB_closed hB_sub
  intro g₀ hg₀
  have hL₀ : piToCLM g₀ ∈ VariationalAnalysis.clarkeSubdiff f x :=
    VariationalAnalysis.clarkeJacobian_subset_clarkeSubdiff f x hg₀
  have hpi_sub : piToCLM g₀ ∈ convexHull ℝ B := by
    by_contra hnot
    obtain ⟨Λ, α, hlt, hgt⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ B) hB_cpt.convexHull.isClosed hnot
    let evalDual := Λ.toLinearMap.comp
      (LinearMap.toContinuousLinearMap : Module.Dual ℝ (Fin n → ℝ) ≃ₗ[ℝ] _).toLinearMap
    let v : Fin n → ℝ := (Module.evalEquiv ℝ (Fin n → ℝ)).symm evalDual
    have hv : ∀ L : (Fin n → ℝ) →L[ℝ] ℝ, Λ L = L v := fun L ↦
      (Module.apply_evalEquiv_symm_apply ℝ (Fin n → ℝ) L evalDual).symm
    have hr_exists : ∃ r > 0, Metric.ball x (2 * r) ⊆ interior U ∧
        ∀ z ∈ Metric.ball x (2 * r), z ∈ W → DifferentiableAt ℝ f z → fderiv ℝ f z v ≤ α := by
      by_contra hno; push Not at hno
      obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.1 (interior_mem_nhds.2 hU)
      let rn (k : ℕ) : ℝ := min (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)
      choose zs hzs_b hzsW hzsd hzs_gt using fun k ↦
        hno (rn k) (lt_min (half_pos hr₀) (by positivity))
          ((Metric.ball_subset_ball
            (by linarith [min_le_left (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)])).trans hball₀)
      obtain ⟨M, _, φ, hφ, hlim⟩ :=
        (isCompact_closedBall (0 : (Fin n → ℝ) →L[ℝ] ℝ) (K : ℝ)).tendsto_subseq fun k ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          have hball_k : zs k ∈ Metric.ball x (2 * rn k) := hzs_b k
          have hle_k : dist (zs k) x < r₀ := (Metric.mem_ball.1 hball_k).trans_le
            (by linarith [min_le_left (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)])
          exact norm_fderiv_le_of_lipschitzOn ℝ (Filter.mem_of_superset
            (isOpen_interior.mem_nhds (hball₀ hle_k)) interior_subset) hlip
      have hzs_t : Tendsto zs atTop (𝓝 x) :=
        tendsto_iff_dist_tendsto_zero.2 <|
          squeeze_zero (g := fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) (fun _ ↦ dist_nonneg)
            (fun k ↦ by
              have hball_k : dist (zs k) x < 2 * rn k := Metric.mem_ball.1 (hzs_b k)
              dsimp only [rn] at hball_k
              linarith [hball_k, min_le_right (r₀ / 2) (((k : ℝ) + 1)⁻¹ / 2)])
            (by simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hM_in : M ∈ B := ⟨zs ∘ φ, hzs_t.comp hφ.tendsto_atTop,
        fun k ↦ ⟨hzsW (φ k), hzsd (φ k)⟩, ((clmToPiCLE n).continuous.tendsto M).comp hlim⟩
      exact (hv M ▸ hlt M (subset_convexHull ℝ B hM_in)).not_ge
        (ge_of_tendsto (((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto M).comp hlim)
          (.of_forall fun k ↦ (hzs_gt (φ k)).le))
    obtain ⟨r, hr, hball_sub, hderiv_le⟩ := hr_exists
    have hlimsup : VariationalAnalysis.clarkeDirDeriv f x v ≤ (α : EReal) := by
      rw [VariationalAnalysis.clarkeDirDeriv_def]
      refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
      refine Filter.mem_of_superset (Filter.prod_mem_prod (Metric.ball_mem_nhds x hr)
        (Ioo_mem_nhdsGT (div_pos hr (by positivity : (0 : ℝ) < ‖v‖ + 1)))) ?_
      rintro ⟨y, t⟩ ⟨hy, ht0, htlt⟩
      exact EReal.coe_le_coe_iff.2 (diff_div_le_of_ae_fderiv_le_open hW_null hr
        (hlip.mono (hball_sub.trans interior_subset)) hderiv_le hy ht0 (by
          have h1 := (by nlinarith [norm_nonneg v] : t * ‖v‖ ≤ t * (‖v‖ + 1)).trans_lt
            (mul_lt_mul_of_pos_right htlt (by positivity))
          rwa [div_mul_cancel₀ _ (by positivity)] at h1))
    exact (hv (piToCLM g₀) ▸ hgt).not_ge (EReal.coe_le_coe_iff.1 ((hL₀ v).trans hlimsup))
  let e := (clmToPiCLE n).toLinearMap
  have himg : e '' B = bouligandGradAvoid f W x := by
    ext g; simp only [mem_image, B, mem_ofPred_eq]
    exact ⟨fun ⟨L, hL, hLg⟩ ↦ hLg ▸ hL, fun hg ↦ ⟨piToCLM g, by simpa [clmToPi_piToCLM] using hg,
      clmToPi_piToCLM g⟩⟩
  rw [← himg, ← e.image_convexHull]
  refine ⟨piToCLM g₀, hpi_sub, clmToPi_piToCLM g₀⟩

/-- Definability of `bouligandGradAvoid f W` when `f` and `W` are `D`-definable. -/
lemma isDefinable_bouligandGradAvoid_on_open {D : Real.OMinimalStructure} {n : ℕ}
    {f : (Fin n → ℝ) → ℝ} {W : Set (Fin n → ℝ)}
    (hW_def : D.IsDefinable W) (hf : D.IsDefinableFun Set.univ f) :
    IsDefinableSetValuedMap D (bouligandGradAvoid f W) := by
  rw [isDefinableSetValuedMap_iff]
  have hU : D.IsDefinable (Set.univ : Set (Fin ((n + n + 1) + (n + n)) → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D ((n + n + 1) + (n + n))
  let ix : Fin n → Fin ((n + n + 1) + (n + n)) :=
    fun i ↦ Fin.castAdd (n + n) (Fin.castSucc (Fin.castAdd n i))
  let iv : Fin n → Fin ((n + n + 1) + (n + n)) :=
    fun i ↦ Fin.castAdd (n + n) (Fin.castSucc (Fin.natAdd n i))
  let iε : Fin ((n + n + 1) + (n + n)) := Fin.castAdd (n + n) (Fin.last (n + n))
  let iy : Fin n → Fin ((n + n + 1) + (n + n)) := fun i ↦ Fin.natAdd (n + n + 1) (Fin.castAdd n i)
  let iw : Fin n → Fin ((n + n + 1) + (n + n)) := fun i ↦ Fin.natAdd (n + n + 1) (Fin.natAdd n i)
  let σyw : Fin (n + n) → Fin ((n + n + 1) + (n + n)) := Fin.addCases iy iw
  have hW_y : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ | (fun i ↦ q (iy i)) ∈ W} :=
    hW_def.preimage_coord iy
  have hfd : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ |
      HasFDerivAt f (piToCLM (fun i ↦ q (iw i))) (fun i ↦ q (iy i))} := by
    refine ((isDefinable_hasFDerivAt_graph hf).preimage_coord σyw).of_eq (Set.ext fun q ↦ ?_)
    have hL : Real.OMinimalStructure.splitLeft (q ∘ σyw) = fun i ↦ q (iy i) := by
      ext i; change q (Fin.addCases iy iw (Fin.castAdd n i)) = q (iy i)
      rw [Fin.addCases_left]
    have hR : Real.OMinimalStructure.splitRight (q ∘ σyw) = fun i ↦ q (iw i) := by
      ext i; change q (Fin.addCases iy iw (Fin.natAdd n i)) = q (iw i)
      rw [Fin.addCases_right]
    change HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight (q ∘ σyw)))
        (Real.OMinimalStructure.splitLeft (q ∘ σyw)) ↔ _
    rw [hL, hR]; rfl
  have hyx_i : ∀ i : Fin n, D.IsDefinable
      {q : Fin ((n + n + 1) + (n + n)) → ℝ | |q (iy i) - q (ix i)| < q iε} :=
    fun i ↦ (Real.OMinimalStructure.IsDefinable.lt_fun
      ((Real.OMinimalStructure.IsDefinableFun.proj hU (iy i)).sub
        (Real.OMinimalStructure.IsDefinableFun.proj hU (ix i))).abs
      (Real.OMinimalStructure.IsDefinableFun.proj hU iε)).of_eq
      (by ext q; simp only [mem_ofPred_eq, mem_univ, true_and])
  have hyx : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ |
      ∀ i : Fin n, |q (iy i) - q (ix i)| < q iε} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin hyx_i).of_eq
      (by ext q; simp only [mem_iInter, mem_ofPred_eq])
  have hwv_i : ∀ i : Fin n, D.IsDefinable
      {q : Fin ((n + n + 1) + (n + n)) → ℝ | |q (iw i) - q (iv i)| < q iε} :=
    fun i ↦ (Real.OMinimalStructure.IsDefinable.lt_fun
      ((Real.OMinimalStructure.IsDefinableFun.proj hU (iw i)).sub
        (Real.OMinimalStructure.IsDefinableFun.proj hU (iv i))).abs
      (Real.OMinimalStructure.IsDefinableFun.proj hU iε)).of_eq
      (by ext q; simp only [mem_ofPred_eq, mem_univ, true_and])
  have hwv : D.IsDefinable {q : Fin ((n + n + 1) + (n + n)) → ℝ |
      ∀ i : Fin n, |q (iw i) - q (iv i)| < q iε} :=
    (Real.OMinimalStructure.IsDefinable.iInter_fin hwv_i).of_eq
      (by ext q; simp only [mem_iInter, mem_ofPred_eq])
  have hex_yw := (hW_y.inter (hyx.inter (hfd.inter hwv))).exists_append
  have himp :=
    ((Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (n + n))).compl.union
      hex_yw).forall_snoc
  refine himp.of_eq (Set.ext fun z ↦ ?_)
  simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, or_iff_not_imp_left, not_not,
    Fin.snoc_last]
  set x := Real.OMinimalStructure.splitLeft z
  set g := Real.OMinimalStructure.splitRight z
  have hrew : ∀ (ε : ℝ) (p : Fin (n + n) → ℝ),
      ((fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) ∈ W ∧
        (∀ i : Fin n, |Fin.append (Fin.snoc z ε) p (iy i) - Fin.append (Fin.snoc z ε) p (ix i)| <
          Fin.append (Fin.snoc z ε) p iε) ∧
        HasFDerivAt f (piToCLM (fun i ↦ Fin.append (Fin.snoc z ε) p (iw i)))
          (fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) ∧
        ∀ i : Fin n, |Fin.append (Fin.snoc z ε) p (iw i) - Fin.append (Fin.snoc z ε) p (iv i)| <
          Fin.append (Fin.snoc z ε) p iε) ↔
      (Real.OMinimalStructure.splitLeft p ∈ W ∧
        (∀ i : Fin n, |Real.OMinimalStructure.splitLeft p i - x i| < ε) ∧
        HasFDerivAt f (piToCLM (Real.OMinimalStructure.splitRight p))
          (Real.OMinimalStructure.splitLeft p) ∧
        ∀ i : Fin n, |Real.OMinimalStructure.splitRight p i - g i| < ε) := fun ε p ↦ by
    have hay : (fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) = Real.OMinimalStructure.splitLeft p :=
      funext fun _ ↦ Fin.append_right ..
    have haw : (fun i ↦ Fin.append (Fin.snoc z ε) p (iw i)) = Real.OMinimalStructure.splitRight p :=
      funext fun _ ↦ Fin.append_right ..
    have hay_pt : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (iy i) =
        Real.OMinimalStructure.splitLeft p i := fun _ ↦ Fin.append_right ..
    have haw_pt : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (iw i) =
        Real.OMinimalStructure.splitRight p i := fun _ ↦ Fin.append_right ..
    have hax : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (ix i) = x i := fun i ↦ by
      rw [Fin.append_left]; exact Fin.snoc_castSucc _ _ (Fin.castAdd n i)
    have hav : ∀ i : Fin n, Fin.append (Fin.snoc z ε) p (iv i) = g i := fun i ↦ by
      rw [Fin.append_left]; exact Fin.snoc_castSucc _ _ (Fin.natAdd n i)
    have haε : Fin.append (Fin.snoc z ε) p iε = ε := by
      rw [Fin.append_left]; exact Fin.snoc_last ..
    rw [hay, haw, haε]; simp_rw [hay_pt, haw_pt, hax, hav]
  have hequiv : (∀ ε : ℝ, 0 < ε → ∃ p : Fin (n + n) → ℝ,
      (fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) ∈ W ∧
      (∀ i : Fin n, |Fin.append (Fin.snoc z ε) p (iy i) - Fin.append (Fin.snoc z ε) p (ix i)| <
        Fin.append (Fin.snoc z ε) p iε) ∧
      HasFDerivAt f (piToCLM (fun i ↦ Fin.append (Fin.snoc z ε) p (iw i)))
        (fun i ↦ Fin.append (Fin.snoc z ε) p (iy i)) ∧
      ∀ i : Fin n, |Fin.append (Fin.snoc z ε) p (iw i) - Fin.append (Fin.snoc z ε) p (iv i)| <
        Fin.append (Fin.snoc z ε) p iε) ↔
      ∀ ε : ℝ, 0 < ε → ∃ y w : Fin n → ℝ, y ∈ W ∧ (∀ i, |y i - x i| < ε) ∧
        HasFDerivAt f (piToCLM w) y ∧ (∀ i, |w i - g i| < ε) := by
    refine forall₂_congr fun ε _ ↦ (exists_congr fun p ↦ hrew ε p).trans ?_
    exact ⟨fun ⟨p, hp⟩ ↦ ⟨Real.OMinimalStructure.splitLeft p,
      Real.OMinimalStructure.splitRight p, hp⟩,
      fun ⟨y, w, h⟩ ↦ ⟨Fin.append y w, by simpa using h⟩⟩
  refine hequiv.trans ?_
  constructor
  · intro hall
    choose y w hyW hyx' hfd' hwv' using fun k : ℕ ↦ hall ((k : ℝ) + 1)⁻¹ (by positivity)
    have htend : ∀ (a : ℕ → Fin n → ℝ) (a₀ : Fin n → ℝ),
        (∀ k i, |a k i - a₀ i| < ((k : ℝ) + 1)⁻¹) → Tendsto a atTop (𝓝 a₀) := by
      intro a a₀ ha; rw [tendsto_pi_nhds]; intro i; rw [Metric.tendsto_atTop]; intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      refine ⟨N, fun k hk ↦ ?_⟩
      have hle : ((k : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      calc
        dist (a k i) (a₀ i) = |a k i - a₀ i| := Real.dist_eq _ _
        _ < ((k : ℝ) + 1)⁻¹ := ha k i
        _ ≤ ((N : ℝ) + 1)⁻¹ := hle
        _ = 1 / ((N : ℝ) + 1) := (one_div _).symm
        _ < ε := hN
    refine ⟨y, htend y x hyx', fun k ↦ ⟨hyW k, (hfd' k).differentiableAt⟩, ?_⟩
    have hfd_eq : (fun k ↦ clmToPi (fderiv ℝ f (y k))) = w :=
      funext fun k ↦ by rw [(hfd' k).fderiv, clmToPi_piToCLM]
    rw [hfd_eq]; exact htend w g hwv'
  · rintro ⟨u, hux, hud, huf⟩ ε hε
    have hx_ball : ∀ᶠ k in atTop, ∀ i : Fin n, |u k i - x i| < ε := by
      filter_upwards [hux (Metric.ball_mem_nhds x hε)] with k hk i
      have := norm_le_pi_norm (u k - x) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    have hv_ball : ∀ᶠ k in atTop, ∀ i : Fin n, |clmToPi (fderiv ℝ f (u k)) i - g i| < ε := by
      filter_upwards [huf (Metric.ball_mem_nhds g hε)] with k hk i
      have := norm_le_pi_norm (clmToPi (fderiv ℝ f (u k)) - g) i
      rw [Pi.sub_apply, Real.norm_eq_abs] at this
      exact this.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hk)
    obtain ⟨k, hk1, hk2⟩ := (hx_ball.and hv_ball).exists
    refine ⟨u k, clmToPi (fderiv ℝ f (u k)), (hud k).1, hk1, ?_, hk2⟩
    rw [piToCLM_clmToPi]; exact (hud k).2.hasFDerivAt

private lemma isPreconnected_subset_or_disjoint_of_disjoint_frontier {α : Type*}
    [TopologicalSpace α] {J S : Set α} (hJ : IsPreconnected J) (hd : Disjoint J (frontier S)) :
    J ⊆ S ∨ Disjoint J S := by
  have hcov : J ⊆ interior S ∪ (closure S)ᶜ := fun x hx ↦ by
    by_cases h : x ∈ interior S
    · exact Or.inl h
    · exact Or.inr fun hcl ↦ disjoint_left.mp hd hx ⟨hcl, h⟩
  by_cases h1 : (J ∩ interior S).Nonempty
  · by_cases h2 : (J ∩ (closure S)ᶜ).Nonempty
    · exfalso
      obtain ⟨y, _, hyint, hyncl⟩ := hJ (interior S) (closure S)ᶜ isOpen_interior
        isClosed_closure.isOpen_compl hcov h1 h2
      exact hyncl (subset_closure (interior_subset hyint))
    · rw [Set.not_nonempty_iff_eq_empty] at h2
      refine Or.inl fun x hx ↦ ?_
      rcases hcov hx with hint | hncl
      · exact interior_subset hint
      · exfalso; exact Set.notMem_empty x (h2 ▸ ⟨hx, hncl⟩)
  · rw [Set.not_nonempty_iff_eq_empty] at h1
    refine Or.inr (disjoint_left.mpr fun x hxJ hxS ↦ ?_)
    rcases hcov hxJ with hint | hncl
    · exact Set.notMem_empty x (h1 ▸ ⟨hxJ, hint⟩)
    · exact hncl (subset_closure hxS)

/-- **Open-bottom definable stabilization**: any finite `D`-definable cover of `U × (0, δ)`
admits an open sub-box `Box ⊆ U` and `δ' ∈ (0, δ]` such that `Box × (0, δ')` lies in a single
cover member `S j`. -/
lemma exists_box_Ioo_subset_of_definable_cover {D : Real.OMinimalStructure} {d r : ℕ}
    (_hr : 0 < r) {U : Set (Fin d → ℝ)} (hUo : IsOpen U) (hUne : U.Nonempty)
    (hU_def : D.IsDefinable U) {δ : ℝ} (hδ : 0 < δ)
    {S : Fin r → Set (Fin (d + 1) → ℝ)} (hS_def : ∀ j : Fin r, D.IsDefinable (S j))
    (hcov : ∀ u ∈ U, ∀ s ∈ Ioo 0 δ, ∃ j : Fin r, Fin.snoc u s ∈ S j) :
    ∃ (a b : Fin d → ℝ) (δ' : ℝ) (j : Fin r), (∀ i : Fin d, a i < b i) ∧
      0 < δ' ∧ δ' ≤ δ ∧
      (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ⊆ U ∧
      ∀ u ∈ Set.pi Set.univ (fun i ↦ Ioo (a i) (b i)), ∀ s ∈ Ioo 0 δ',
        Fin.snoc u s ∈ S j := by
  classical
  let σ : Fin (d + 1) → Fin (d + 2) :=
    Fin.lastCases (Fin.last (d + 1)) (fun i ↦ i.castSucc.castSucc)
  let A : Fin r → Set (Fin d → ℝ) := fun j ↦
    {u ∈ U | ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧ ∀ s : ℝ, 0 < s → s < ε → Fin.snoc u s ∈ S j}
  have hA_def : ∀ j : Fin r, D.IsDefinable (A j) := fun j ↦ by
    have hSJ : D.IsDefinable {w : Fin (d + 2) → ℝ |
        Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (d + 1))) ∈ S j} := by
      refine ((hS_def j).preimage_coord σ).of_eq (Set.ext fun w ↦ ?_)
      have hEq : w ∘ σ = Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (d + 1))) := by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [σ, Fin.init]
      change w ∘ σ ∈ S j ↔ _; rw [hEq]; rfl
    have hs_pos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (d + 1))
    have hs_lt := Real.OMinimalStructure.IsDefinable.lt_coord D
      (Fin.last (d + 1)) (Fin.last d).castSucc
    have hall_s := ((hs_pos.inter hs_lt).compl.union hSJ).forall_snoc
    have hε_pos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last d)
    have hε_le := Real.OMinimalStructure.IsDefinable.coord_le_const D (Fin.last d) δ
    have hex_ε := (hε_pos.inter (hε_le.inter hall_s)).exists_snoc
    refine (hU_def.inter hex_ε).of_eq (Set.ext fun u ↦ ?_)
    simp only [A, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
      or_iff_not_imp_left, not_not, Fin.snoc_last]
    refine and_congr_right fun _ ↦ exists_congr fun ε ↦
      and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun s ↦ ?_
    have hinit : Fin.init (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) u ε) s)) =
        u := by
      rw [Fin.init_snoc, Fin.init_snoc]
    have hε' : (Fin.snoc (α := fun _ ↦ ℝ) (Fin.snoc (α := fun _ ↦ ℝ) u ε) s)
        (Fin.last d).castSucc = ε := by
      rw [Fin.snoc_castSucc, Fin.snoc_last]
    rw [hinit, hε']; tauto
  have hU_cov : U ⊆ ⋃ j : Fin r, A j := fun u huU ↦ by
    let F : Fin r → Set ℝ := fun j ↦ {s : ℝ | 0 < s ∧ s < δ ∧ Fin.snoc u s ∈ S j}
    have hF_fin : ∀ j : Fin r, (frontier (F j)).Finite := fun j ↦ by
      have h1 : D.IsDefinable {v : Fin 1 → ℝ | 0 < v 0 ∧ v 0 < δ ∧ Fin.snoc u (v 0) ∈ S j} := by
        have hpos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (0 : Fin 1)
        have hlt := Real.OMinimalStructure.IsDefinable.coord_lt_const D (0 : Fin 1) δ
        have hsnoc : D.IsDefinableMap Set.univ (fun v : Fin 1 → ℝ ↦ Fin.snoc u (v 0)) := by
          refine ⟨Real.OMinimalStructure.IsDefinable.univ D 1, fun k ↦ ?_⟩
          refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · exact (Real.OMinimalStructure.IsDefinableFun.proj
              (Real.OMinimalStructure.IsDefinable.univ D 1) 0).congr fun v _ ↦ by simp
          · exact (Real.OMinimalStructure.IsDefinableFun.const
              (Real.OMinimalStructure.IsDefinable.univ D 1) (u i)).congr fun v _ ↦ by simp
        exact (hpos.inter (hlt.inter (Real.OMinimalStructure.IsDefinable.preimage_map hsnoc
          (hS_def j)))).of_eq (by ext v; simp)
      have hfupi : F j |>.IsFiniteUnionOfPointsAndIntervals := by
        simpa [F] using h1.isFiniteUnionOfPointsAndIntervals_fin_one
      exact Set.isFiniteUnionOfPointsAndIntervals_iff_finite_frontier.1 hfupi
    let P : Set ℝ := (⋃ j : Fin r, frontier (F j)) ∩ Ioo 0 δ
    have hP_fin : P.Finite := (Set.finite_iUnion hF_fin).inter_of_left _
    let ε : ℝ := if hP : P.Nonempty then min (δ / 2) (hP_fin.toFinset.min' (by
      simpa [Set.Finite.mem_toFinset] using hP)) else δ / 2
    have hε_pos : 0 < ε := by
      dsimp only [ε]; split_ifs with hP
      · refine lt_min (half_pos hδ) ?_
        rw [Finset.lt_min'_iff]; intro s hs; rw [Set.Finite.mem_toFinset] at hs; exact hs.2.1
      · exact half_pos hδ
    have hε_le : ε ≤ δ := by
      dsimp only [ε]; split_ifs
      · exact (min_le_left _ _).trans (half_le_self hδ.le)
      · exact half_le_self hδ.le
    have hdisj : ∀ j : Fin r, Disjoint (Ioo 0 ε) (frontier (F j)) := fun j ↦
      disjoint_left.mpr fun s hs hs_fr ↦ by
        have hsP : s ∈ P := ⟨mem_iUnion.2 ⟨j, hs_fr⟩, hs.1, hs.2.trans_le hε_le⟩
        dsimp only [ε] at hs
        split_ifs at hs with hP
        · have hmin : hP_fin.toFinset.min' (by simpa [Set.Finite.mem_toFinset] using hP) ≤ s :=
            Finset.min'_le _ s (hP_fin.mem_toFinset.2 hsP)
          linarith [hs.2, min_le_right (δ / 2)
            (hP_fin.toFinset.min' (by simpa [Set.Finite.mem_toFinset] using hP))]
        · exact hP ⟨s, hsP⟩
    obtain ⟨j, hj⟩ := hcov u huU (ε / 2) ⟨half_pos hε_pos, (half_lt_self hε_pos).trans_le hε_le⟩
    refine mem_iUnion.2 ⟨j, huU, ε, hε_pos, hε_le, fun s hs0 hsε ↦ ?_⟩
    rcases isPreconnected_subset_or_disjoint_of_disjoint_frontier isPreconnected_Ioo (hdisj j) with
      hsub | hdj
    · exact (hsub ⟨hs0, hsε⟩).2.2
    · exfalso
      exact disjoint_left.1 hdj ⟨half_pos hε_pos, half_lt_self hε_pos⟩
        ⟨half_pos hε_pos, (half_lt_self hε_pos).trans_le hε_le, hj⟩
  let 𝒜 : Finset (Set (Fin d → ℝ)) := insert U (Finset.univ.image A)
  have h𝒜 : ∀ B ∈ 𝒜, D.IsDefinable B := fun B hB ↦ by
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hU_def
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hB'; exact hA_def j
  obtain ⟨𝒟, h𝒟, hcompat⟩ := Real.OMinimalStructure.exists_cellPartition_zero 𝒜 h𝒜
  obtain ⟨W, hW𝒟, _, hWcell, hWdim, hWU⟩ := h𝒟.exists_open_cell_subset_of_isOpen hUo hUne
    fun C hC ↦ hcompat C hC U (Finset.mem_insert_self U _)
  obtain ⟨u₀, hu₀W⟩ := hWcell.nonempty
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hU_cov (hWU hu₀W))
  have hWA : W ⊆ A j := by
    rcases hcompat W hW𝒟 (A j) (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem A (Finset.mem_univ j))) with h | hd
    · exact h
    · exact False.elim (disjoint_left.1 hd hu₀W hj)
  let R : Set (Fin (d + 1) → ℝ) := {w | Fin.init w ∈ W ∧ 0 < w (Fin.last d) ∧
    w (Fin.last d) ≤ δ ∧ ∀ s : ℝ, 0 < s → s < w (Fin.last d) → Fin.snoc (Fin.init w) s ∈ S j}
  have hR_def : D.IsDefinable R := by
    have hSJ : D.IsDefinable {w : Fin (d + 2) → ℝ |
        Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (d + 1))) ∈ S j} := by
      refine ((hS_def j).preimage_coord σ).of_eq (Set.ext fun w ↦ ?_)
      have hEq : w ∘ σ = Fin.snoc (Fin.init (Fin.init w)) (w (Fin.last (d + 1))) := by
        ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [σ, Fin.init]
      change w ∘ σ ∈ S j ↔ _; rw [hEq]; rfl
    have hs_pos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last (d + 1))
    have hs_lt := Real.OMinimalStructure.IsDefinable.lt_coord D
      (Fin.last (d + 1)) (Fin.last d).castSucc
    have hall_s := ((hs_pos.inter hs_lt).compl.union hSJ).forall_snoc
    have hε_pos := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 (Fin.last d)
    have hε_le := Real.OMinimalStructure.IsDefinable.coord_le_const D (Fin.last d) δ
    refine (hWcell.isDefinable.preimage_init.inter (hε_pos.inter (hε_le.inter hall_s))).of_eq
      (Set.ext fun w ↦ ?_)
    simp only [R, mem_ofPred_eq, mem_inter_iff, mem_union, mem_compl_iff,
      or_iff_not_imp_left, not_not, Fin.snoc_last]
    refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall_congr' fun s ↦ ?_
    have hinit : Fin.init (Fin.init (Fin.snoc (α := fun _ ↦ ℝ) w s)) = Fin.init w := by
      rw [Fin.init_snoc]
    have hε' : (Fin.snoc (α := fun _ ↦ ℝ) w s) (Fin.last d).castSucc = w (Fin.last d) :=
      Fin.snoc_castSucc ..
    rw [hinit, hε']; tauto
  obtain ⟨εf, hεf_def, hεf_sel⟩ := Real.OMinimalStructure.exists_definableFun_skolem hR_def
  have hWo : IsOpen W := hWcell.isOpen_of_dim_eq hWdim
  obtain ⟨W', hW'o, ⟨u₁, hu₁W'⟩, _, hW'W, hεf_cont⟩ :=
    Real.OMinimalStructure.exists_continuousOn_open_subset hWo hWcell.nonempty
      (hεf_def.restrict hWcell.isDefinable (subset_univ W))
  have hε₁_mem := hεf_sel u₁ (by
    obtain ⟨_, ε, h1, h2, h3⟩ := hWA (hW'W hu₁W')
    exact ⟨ε, by simpa [R] using ⟨hW'W hu₁W', h1, h2, h3⟩⟩)
  simp only [R, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at hε₁_mem
  let δ' : ℝ := εf u₁ / 2
  have hδ'_pos : 0 < δ' := half_pos hε₁_mem.2.1
  have hδ'_le : δ' ≤ δ := (half_le_self hε₁_mem.2.1.le).trans hε₁_mem.2.2.1
  have hnhds : {u ∈ W' | δ' < εf u} ∈ 𝓝 u₁ := by
    have h1 : εf ⁻¹' Ioi δ' ∈ 𝓝 u₁ :=
      ((hεf_cont u₁ hu₁W').continuousAt (hW'o.mem_nhds hu₁W')).preimage_mem_nhds
        (Ioi_mem_nhds (half_lt_self hε₁_mem.2.1))
    exact Filter.mem_of_superset (Filter.inter_mem (hW'o.mem_nhds hu₁W') h1)
      fun u ⟨hu1, hu2⟩ ↦ ⟨hu1, hu2⟩
  obtain ⟨r₀, hr₀, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  let a : Fin d → ℝ := fun i ↦ u₁ i - r₀ / 2
  let b : Fin d → ℝ := fun i ↦ u₁ i + r₀ / 2
  have hbox_sub : (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ⊆ {u ∈ W' | δ' < εf u} := fun u hu ↦ by
    refine hball ?_
    rw [Metric.mem_ball, dist_pi_lt_iff hr₀]
    intro i; have hi : u i ∈ Ioo (a i) (b i) := hu i (mem_univ i)
    dsimp only [a, b] at hi; rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
  refine ⟨a, b, δ', j, fun i ↦ by dsimp only [a, b]; linarith, hδ'_pos, hδ'_le,
    hbox_sub.trans (fun u hu ↦ hWU (hW'W hu.1)), fun u hu s hs ↦ ?_⟩
  have huW : u ∈ W := hW'W (hbox_sub hu).1
  have hεu := hεf_sel u (by
    obtain ⟨_, ε, h1, h2, h3⟩ := hWA huW
    exact ⟨ε, by simpa [R] using ⟨huW, h1, h2, h3⟩⟩)
  simp only [R, mem_ofPred_eq, Fin.init_snoc, Fin.snoc_last] at hεu
  exact hεu.2.2.2 s hs.1 (hs.2.trans (hbox_sub hu).2)

/-- Open-bottom stabilization for a `D`-definable subset `G` dense in `U × (0, δ)`. -/
lemma exists_box_Ioo_subset_of_dense_open {D : Real.OMinimalStructure} {d : ℕ}
    {U : Set (Fin d → ℝ)} (hUo : IsOpen U) (hUne : U.Nonempty) (hU_def : D.IsDefinable U)
    {δ : ℝ} (hδ : 0 < δ) {G : Set (Fin (d + 1) → ℝ)} (hG_def : D.IsDefinable G)
    (hG_dense : interior ({z : Fin (d + 1) → ℝ |
      Fin.init z ∈ U ∧ 0 < z (Fin.last d) ∧ z (Fin.last d) < δ} \ G) = ∅) :
    ∃ (a b : Fin d → ℝ) (δ' : ℝ), (∀ i : Fin d, a i < b i) ∧
      0 < δ' ∧ δ' ≤ δ ∧
      (Set.pi Set.univ fun i ↦ Ioo (a i) (b i)) ⊆ U ∧
      ∀ u ∈ Set.pi Set.univ (fun i ↦ Ioo (a i) (b i)), ∀ s ∈ Ioo 0 δ',
        Fin.snoc u s ∈ G := by
  let S : Fin 2 → Set (Fin (d + 1) → ℝ) := ![G, Gᶜ]
  have hS_def : ∀ j : Fin 2, D.IsDefinable (S j) := fun j ↦ by
    fin_cases j
    · exact hG_def
    · exact hG_def.compl
  obtain ⟨a, b, δ', j, hab, hδ', hδ'δ, hboxU, hsub⟩ :=
    exists_box_Ioo_subset_of_definable_cover (r := 2) (by norm_num) hUo hUne hU_def hδ hS_def
      fun u _ s _ ↦ by
        by_cases h : Fin.snoc u s ∈ G
        · exact ⟨0, h⟩
        · exact ⟨1, h⟩
  fin_cases j
  · exact ⟨a, b, δ', hab, hδ', hδ'δ, hboxU, hsub⟩
  · exfalso
    let Box : Set (Fin (d + 1) → ℝ) :=
      {z | Fin.init z ∈ Set.pi Set.univ (fun i ↦ Ioo (a i) (b i)) ∧
        0 < z (Fin.last d) ∧ z (Fin.last d) < δ'}
    have hBoxo : IsOpen Box :=
      ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo).preimage continuous_init).inter
        ((isOpen_lt continuous_const (continuous_apply (Fin.last d))).inter
          (isOpen_lt (continuous_apply (Fin.last d)) continuous_const))
    have hBox_sub : Box ⊆ {z : Fin (d + 1) → ℝ |
        Fin.init z ∈ U ∧ 0 < z (Fin.last d) ∧ z (Fin.last d) < δ} \ G := fun z hz ↦ by
      refine ⟨⟨hboxU hz.1, hz.2.1, hz.2.2.trans_le hδ'δ⟩, ?_⟩
      have hsnoc := hsub (Fin.init z) hz.1 (z (Fin.last d)) hz.2
      change Fin.snoc (Fin.init z) (z (Fin.last d)) ∈ Gᶜ at hsnoc
      rwa [Fin.snoc_init_self] at hsnoc
    let z₀ : Fin (d + 1) → ℝ := Fin.snoc (fun i ↦ (a i + b i) / 2) (δ' / 2)
    have hz₀ : z₀ ∈ Box := ⟨fun i _ ↦ by
      simp only [z₀, Fin.init_snoc, mem_Ioo]; exact ⟨by linarith [hab i], by linarith [hab i]⟩,
      by simpa [z₀] using half_pos hδ', by simpa [z₀] using half_lt_self hδ'⟩
    have hint : z₀ ∈ interior ({z : Fin (d + 1) → ℝ |
        Fin.init z ∈ U ∧ 0 < z (Fin.last d) ∧ z (Fin.last d) < δ} \ G) :=
      interior_maximal hBox_sub hBoxo hz₀
    rw [hG_dense] at hint; exact hint

end AvoidAndStabilize

end Optimization
