module

public import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv

import PaperLib.Analysis.AnalyticOMinimality.CellDecomposition
import PaperLib.Analysis.AnalyticOMinimality.CellSlicing
import PaperLib.Analysis.AnalyticOMinimality.DefinableCalculus
import PaperLib.Analysis.AnalyticOMinimality.PiecewiseSmooth
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.BombieriPilaDet
import PaperLib.NumberTheory.Transcendental.PilaWilkie.ReparameterizationCore.EtalePolyStratification
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.Sard.LowDimension
import TauCeti.Geometry.RealAlgebraic.Nash.Comp
import TauCeti.Geometry.RealAlgebraic.Nash.Implicit
import TauCeti.NumberTheory.Height.NumberField

/-!
# Pila–Wilkie Regular Nash Block Family Theorem

Paper-independent proof, from standard Lean axioms, of Pila–Wilkie's (2006) regular Nash block
family counting theorem for rational points on definable families in an o-minimal structure
`Real.OMinimalStructure` admitting uniform $C^r$ Yomdin–Gromov reparameterizations.

## Main results

- `PaperLib.Real.OMinimalStructure.HasFiberDimLe.image_of_isDefinableMap`,
  `PaperLib.Real.OMinimalStructure.HasFiberDimLe.biUnion`: fiber-dimension preservation under
  definable maps and finite definable unions.
- `PaperLib.Real.OMinimalStructure.IsRegularBlock.lift_etale`: étale Nash lifting of a regular
  Nash block along a nonsingular polynomial locus.
- `PaperLib.Real.OMinimalStructure.exists_blockFamily_cover_rationalPoints_of_reparam`,
  `PaperLib.Real.OMinimalStructure.exists_block_cover_rationalPoints_of_reparam`: uniform regular
  Nash block family and single-set covering theorems for rational points.

## References

- J. Pila and A. J. Wilkie, *The rational points of a definable set*, Duke Math. J. 133 (2006),
  no. 3, 591–616.
-/

public section

open Filter MeasureTheory Real Topology
open Real.OMinimalStructure

namespace PaperLib.Real

private lemma append_comp_castAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Fin.append a b ∘ Fin.castAdd n = a := funext (Fin.append_left a b)

private lemma append_comp_natAdd {m n : ℕ} (a : Fin m → ℝ) (b : Fin n → ℝ) :
    Fin.append a b ∘ Fin.natAdd m = b := funext (Fin.append_right a b)

private lemma append_split {m n : ℕ} (z : Fin (m + n) → ℝ) :
    Fin.append (z ∘ Fin.castAdd n) (z ∘ Fin.natAdd m) = z :=
  funext (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

private lemma image_comp_equiv {α β γ : Type*} (e : α ≃ β) (S : Set (α → γ)) :
    (fun z : α → γ ↦ z ∘ e.symm) '' S = {x : β → γ | x ∘ e ∈ S} := by
  ext x; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ by simpa [Function.comp_assoc] using hz,
    fun hx ↦ ⟨x ∘ e, hx, funext fun _ ↦ by simp⟩⟩

/-! ### Section 1: Definable Combinatorics and Fiber-Dimension Invariance -/

namespace OMinimalStructure

private lemma exists_cell_subset_of_compat {D : OMinimalStructure} {r n : ℕ}
    {𝒟 𝒜 : Finset (Set (Fin n → ℝ))} (h𝒟 : D.IsSmoothCellPartition r 𝒟)
    (hc : ∀ C ∈ 𝒟, ∀ A ∈ 𝒜, C ⊆ A ∨ Disjoint C A) {A : Set (Fin n → ℝ)} (hA : A ∈ 𝒜)
    {x : Fin n → ℝ} (hx : x ∈ A) : ∃ C ∈ 𝒟, C ⊆ A ∧ x ∈ C := by
  obtain ⟨C, hC, hxC⟩ := Set.mem_iUnion₂.mp (by rw [h𝒟.2.2]; trivial : x ∈ ⋃ C ∈ 𝒟, C)
  exact ⟨C, hC, (hc C hC A hA).resolve_right fun hd ↦ Set.disjoint_left.mp hd hxC hx, hxC⟩

private lemma volume_image_contDiffOn_zero_of_lt {k d : ℕ} (hkd : k < d)
    {V : Set (Fin k → ℝ)} {g : (Fin k → ℝ) → (Fin d → ℝ)}
    (hg : ContDiffOn ℝ (1 : WithTop ℕ∞) g V) : (volume : Measure (Fin d → ℝ)) (g '' V) = 0 :=
  (hg.differentiableOn (by simp)).addHaar_image_eq_zero_of_finrank_lt_finrank
    (ν := (volume : Measure (Fin d → ℝ))) (by simpa [Module.finrank_fin_fun] using hkd)

private lemma false_of_openProj_cover_measure_zero {D : OMinimalStructure} {n : ℕ} {τ : CellType n}
    {C : Set (Fin n → ℝ)} (hC : D.IsSmoothCell 0 τ C) {ι : Type*} (s : Finset ι)
    (F : ι → Set (Fin τ.dim → ℝ)) (hcov : τ.openProj '' C ⊆ ⋃ i ∈ s, F i)
    (hzero : ∀ i ∈ s, (volume : Measure (Fin τ.dim → ℝ)) (F i) = 0) : False :=
  (hC.isOpen_openProj_image.measure_pos volume (hC.nonempty.image _)).ne' <| le_antisymm
    ((measure_mono hcov).trans
      ((measure_biUnion_finset_le s F).trans (Finset.sum_eq_zero hzero).le)) zero_le

private lemma dim_le_of_subset_image_isDefinableMap {D : OMinimalStructure} {m n n' : ℕ}
    {A : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → (Fin n' → ℝ)} (hf : D.IsDefinableMap A f)
    (hdimA : ∀ (τ : CellType n) (C : Set (Fin n → ℝ)), D.IsSmoothCell 0 τ C → C ⊆ A → τ.dim ≤ m) :
    ∀ (τ' : CellType n') (C' : Set (Fin n' → ℝ)),
      D.IsSmoothCell 0 τ' C' → C' ⊆ f '' A → τ'.dim ≤ m := by
  classical
  intro τ' C' hC' hC'sub; by_contra hgt; push Not at hgt
  let B := {x : Fin n → ℝ | x ∈ A ∧ f x ∈ C'}
  have hB_def : D.IsDefinable B := IsDefinable.preimage_map hf hC'.isDefinable
  obtain ⟨𝒟, h𝒟_part, h𝒟_compat, _, h𝒟_cf⟩ := exists_cellPartition_smooth_fin_nat (D := D) 1 {B}
    (fun S hS ↦ by simpa [Finset.mem_singleton.mp hS] using hB_def) (fun _ : Fin τ'.dim ↦ B)
    (fun i x ↦ τ'.openProj (f x) i) (fun i ↦ (hf.2 (τ'.coordIdx i)).mono hB_def fun _ hx ↦ hx.1)
  refine false_of_openProj_cover_measure_zero hC' (𝒟.filter fun E ↦ E ⊆ B)
    (fun E ↦ (fun x ↦ τ'.openProj (f x)) '' E) (fun _ h ↦ ?_) fun E hE ↦ ?_
  · obtain ⟨y, hyC', rfl⟩ := h; obtain ⟨x, hxA, rfl⟩ := hC'sub hyC'
    obtain ⟨E, hE𝒟, hEB, hxE⟩ :=
      exists_cell_subset_of_compat h𝒟_part h𝒟_compat (Finset.mem_singleton_self B) ⟨hxA, hyC'⟩
    exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hE𝒟, hEB⟩, x, hxE, rfl⟩
  · obtain ⟨hE𝒟, hEB⟩ := Finset.mem_filter.mp hE; obtain ⟨τE, hE_cell⟩ := h𝒟_part.1 E hE𝒟
    have hE_dim := lt_of_le_of_lt
      (hdimA τE E (hE_cell.of_le (Nat.zero_le 1)) (hEB.trans fun _ h ↦ h.1)) hgt
    choose g hg_cd hg_eq using fun i : Fin τ'.dim ↦ (h𝒟_cf E hE𝒟 τE hE_cell i hEB).2
    rw [show (fun x ↦ τ'.openProj (f x)) '' E = (fun u i ↦ g i u) '' (τE.openProj '' E) by
      ext v; simp only [Set.mem_image]
      exact ⟨fun ⟨x, hxE, hxv⟩ ↦ ⟨τE.openProj x, ⟨x, hxE, rfl⟩,
          funext fun i ↦ by rw [← hxv, ← hg_eq i x hxE]⟩,
        fun ⟨_, ⟨x, hxE, rfl⟩, hgv⟩ ↦ ⟨x, hxE, funext fun i ↦ by rw [← hgv]; exact hg_eq i x hxE⟩⟩]
    exact volume_image_contDiffOn_zero_of_lt hE_dim (contDiffOn_pi.mpr hg_cd)

/-- **Definable maps preserve fiber-dimension bounds.**
If `X ⊆ ℝ^{p + n}` is `D`-definable with `HasFiberDimLe D m X` and `f : X → ℝ^{n'}` is a
`D`-definable map, then the fiberwise image family
`{(w, y') | ∃ y, (w, y) ∈ X ∧ f (w, y) = y'}` also satisfies `HasFiberDimLe m`. -/
theorem HasFiberDimLe.image_of_isDefinableMap {D : OMinimalStructure} {m p n n' : ℕ}
    {X : Set (Fin (p + n) → ℝ)} {f : (Fin (p + n) → ℝ) → (Fin n' → ℝ)}
    (hX_dim : HasFiberDimLe D m X) (hf : D.IsDefinableMap X f) :
    HasFiberDimLe D m {z : Fin (p + n') → ℝ |
      ∃ y : Fin n → ℝ, Fin.append (z ∘ Fin.castAdd n') y ∈ X ∧
        f (Fin.append (z ∘ Fin.castAdd n') y) = z ∘ Fin.natAdd p} := by
  rw [hasFiberDimLe_iff]; intro w τ' C' hC' hC'sub
  have hXw := hf.1.fiber_left w
  have hfw_def : D.IsDefinableMap {y | Fin.append w y ∈ X} (fun y ↦ f (Fin.append w y)) :=
    ⟨hXw, fun j ↦ (hf.2 j).comp_map ⟨hXw, Fin.addCases
      (fun i ↦ (IsDefinableFun.const hXw (w i)).congr fun _ _ ↦ by simp)
      (fun r ↦ (IsDefinableFun.proj hXw r).congr fun _ _ ↦ by simp)⟩ fun _ h ↦ h⟩
  exact dim_le_of_subset_image_isDefinableMap hfw_def (hasFiberDimLe_iff.mp hX_dim w) τ' C' hC'
    fun y' hy' ↦ by
      obtain ⟨y, hyX, hfy⟩ := hC'sub hy'
      rw [append_comp_castAdd] at hyX hfy; rw [append_comp_natAdd] at hfy; exact ⟨y, hyX, hfy⟩

/-- **Finite definable unions preserve fiber-dimension bounds.** -/
theorem HasFiberDimLe.biUnion {D : OMinimalStructure} {m p n : ℕ} {ι : Type*} (s : Finset ι)
    {F : ι → Set (Fin (p + n) → ℝ)} (hF_def : ∀ i ∈ s, D.IsDefinable (F i))
    (hF_dim : ∀ i ∈ s, HasFiberDimLe D m (F i)) : HasFiberDimLe D m (⋃ i ∈ s, F i) := by
  classical
  rw [hasFiberDimLe_iff]; intro w τ C hC hCsub; by_contra hgt; push Not at hgt
  let 𝒜 := insert C (s.image fun i ↦ {y : Fin n → ℝ | Fin.append w y ∈ F i})
  obtain ⟨𝒟, h𝒟_part, h𝒟_compat⟩ := exists_cellPartition_smooth_nat (D := D) 1 𝒜 fun A hA ↦ by
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact hC.isDefinable
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hA'; exact (hF_def i hi).fiber_left w
  refine false_of_openProj_cover_measure_zero hC (𝒟.filter fun E ↦ E ⊆ C) (fun E ↦ τ.openProj '' E)
    (fun _ h ↦ ?_) fun E hE ↦ ?_
  · obtain ⟨y, hyC, rfl⟩ := h
    obtain ⟨E, hE𝒟, hEC, hyE⟩ :=
      exists_cell_subset_of_compat h𝒟_part h𝒟_compat (Finset.mem_insert_self C _) hyC
    exact Set.mem_iUnion₂.mpr ⟨E, Finset.mem_filter.mpr ⟨hE𝒟, hEC⟩, y, hyE, rfl⟩
  · obtain ⟨hE𝒟, hEC⟩ := Finset.mem_filter.mp hE
    obtain ⟨τE, hE_cell⟩ := h𝒟_part.1 E hE𝒟; obtain ⟨y₀, hy₀E⟩ := hE_cell.nonempty
    obtain ⟨i, hi, hy₀Fi⟩ := Set.mem_iUnion₂.mp (hCsub (hEC hy₀E))
    have hEFi := (h𝒟_compat E hE𝒟 _
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hi))).resolve_right
      fun hd ↦ Set.disjoint_left.mp hd hy₀E hy₀Fi
    have hE_dim := lt_of_le_of_lt
      (hasFiberDimLe_iff.mp (hF_dim i hi) w τE E (hE_cell.of_le (Nat.zero_le 1)) hEFi) hgt
    obtain ⟨_, Ψ, _, hΨ_cd, hΨ_img, hΨ_inv⟩ := hE_cell.exists_param
    rw [show τ.openProj '' E = (τ.openProj ∘ Ψ) '' (τE.openProj '' E) by
      ext v; simp only [Set.mem_image, Function.comp_apply]
      exact ⟨fun ⟨y, hyE, hyv⟩ ↦ ⟨τE.openProj y, ⟨y, hyE, rfl⟩, by rw [hΨ_inv y hyE, hyv]⟩,
        fun ⟨u, hu, huv⟩ ↦ ⟨Ψ u, (hΨ_img u hu).1, huv⟩⟩]
    exact volume_image_contDiffOn_zero_of_lt hE_dim
      (((CellType.contDiff_openProj τ).of_le le_top).comp_contDiffOn hΨ_cd)

private lemma hasFiberDimLe_biUnion_cells_lt {D : OMinimalStructure} {p n b : ℕ}
    (𝒟 : Finset (Set (Fin (p + n) → ℝ)))
    (h𝒟 : ∀ C ∈ 𝒟, ∃ τ : CellType (p + n), D.IsSmoothCell 1 τ C ∧
      (CellType.rightSuffix (p := p) (n := n) τ).dim < b) :
    HasFiberDimLe D (b - 1) (⋃ C ∈ 𝒟, C) :=
  HasFiberDimLe.biUnion 𝒟 (fun C hC ↦ let ⟨_, hc, _⟩ := h𝒟 C hC; hc.isDefinable) fun C hC ↦ by
    obtain ⟨_, hC_cell, hlt⟩ := h𝒟 C hC; rw [hasFiberDimLe_iff]; intro w τ' C' hC' hC'C
    have := (hC'.dim_le_and_eq_of_subset
      ((hC_cell.of_le (Nat.zero_le 1)).fiber_left w (hC'.nonempty.mono hC'C)) hC'C).1; omega

private lemma isDefinable_fiberImage {D : OMinimalStructure} {p n n' : ℕ}
    {X : Set (Fin (p + n) → ℝ)} {f : (Fin (p + n) → ℝ) → (Fin n' → ℝ)}
    (hf : D.IsDefinableMap X f) :
    D.IsDefinable {z : Fin (p + n') → ℝ | ∃ y : Fin n → ℝ,
      Fin.append (z ∘ Fin.castAdd n') y ∈ X ∧
        f (Fin.append (z ∘ Fin.castAdd n') y) = z ∘ Fin.natAdd p} := by
  have hg : D.IsDefinableMap X (fun z ↦ Fin.append (z ∘ Fin.castAdd n) (f z)) := ⟨hf.1, Fin.addCases
    (fun a ↦ (IsDefinableFun.proj hf.1 (Fin.castAdd n a)).congr fun _ _ ↦ by simp [Fin.append_left])
    (fun i ↦ (hf.2 i).congr fun _ _ ↦ by simp [Fin.append_right])⟩
  refine (IsDefinable.image_map hg hf.1 subset_rfl).of_eq (Set.ext fun z ↦ ?_)
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨fun ⟨z₀, hz₀, hgz⟩ ↦ hgz ▸ ⟨z₀ ∘ Fin.natAdd p, by rwa [append_comp_castAdd, append_split],
      by rw [append_comp_castAdd, append_split, append_comp_natAdd]⟩,
    fun ⟨y, hyX, hfy⟩ ↦ ⟨Fin.append (z ∘ Fin.castAdd n') y, hyX,
      by rw [append_comp_castAdd, hfy, append_split]⟩⟩

/-! ### Section 2: Fixed-Embedding Regular Nash Blocks and Étale Lifting -/

private def IsRegularBlockWith (D : OMinimalStructure) {n : ℕ} (b : ℕ) (σ : Fin b ↪ Fin n)
    (B : Set (Fin n → ℝ)) : Prop :=
  D.IsDefinable B ∧ IsConnected B ∧ ∃ (U : Set (Fin b → ℝ)) (ψ : (Fin b → ℝ) → (Fin n → ℝ)),
    IsOpen U ∧ IsConnected U ∧ D.IsDefinable U ∧ (∀ u ∈ U, (ψ u) ∘ σ = u) ∧
    (∀ u ∈ U, ∀ i : Fin n, TauCeti.IsNashAt (fun v ↦ ψ v i) u) ∧ B = ψ '' U

private def IsDefinableBlockFamilyWith (D : OMinimalStructure) {P n : ℕ} (b : ℕ)
    (σ : Fin b ↪ Fin n) (W : Set (Fin (P + n) → ℝ)) : Prop :=
  D.IsDefinable W ∧ ∀ w : Fin P → ℝ, ({y : Fin n → ℝ | Fin.append w y ∈ W}).Nonempty →
    IsRegularBlockWith D b σ {y : Fin n → ℝ | Fin.append w y ∈ W}

private lemma rightSuffix_dim_eq_zero_of_finite_fibers {D : OMinimalStructure} {b r : ℕ}
    {τ : CellType (b + r)} {C : Set (Fin (b + r) → ℝ)} (hC : D.IsSmoothCell 0 τ C)
    (hfin : ∀ u : Fin b → ℝ, {v : Fin r → ℝ | Fin.append u v ∈ C}.Finite) :
    (CellType.rightSuffix (p := b) (n := r) τ).dim = 0 := by
  obtain ⟨z, hz⟩ := hC.nonempty
  have hF := hC.fiber_left (z ∘ Fin.castAdd r)
    ⟨z ∘ Fin.natAdd b, by rw [Set.mem_ofPred_eq, append_split]; exact hz⟩
  by_contra hne0
  obtain ⟨x, hx⟩ := hF.nonempty.image _
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_openProj_image x hx
  let k0 : Fin (CellType.rightSuffix (p := b) (n := r) τ).dim := ⟨0, Nat.pos_of_ne_zero hne0⟩
  let f : ℝ → _ := fun t ↦ Function.update x k0 (x k0 + t)
  have hf_inj : Function.Injective f := fun _ _ h ↦ by
    have := congrFun h k0; simp only [f, Function.update_self] at this; linarith
  have hf_maps : Set.MapsTo f (Set.Ioo (0 : ℝ) ε) _ := fun t ht ↦ hball <| by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]; intro k; by_cases hk : k = k0
    · subst hk; simpa [f, Real.dist_eq, abs_of_pos ht.1] using ht.2
    · simp [f, hk, hε]
  exact (((Set.Ioo_infinite hε).image hf_inj.injOn).mono hf_maps.image_subset) ((hfin _).image _)

private lemma exists_equiv_embed {m b : ℕ} (σ : Fin b ↪ Fin m) :
    ∃ (_ : b ≤ m) (e : Fin (b + (m - b)) ≃ Fin m),
      ∀ k : Fin b, e (Fin.castAdd (m - b) k) = σ k := by
  have hbm : b ≤ m := by simpa [Fintype.card_fin] using Fintype.card_le_of_injective σ σ.injective
  let S : Finset (Fin m) := Finset.univ.image σ
  have hSc : Sᶜ.card = m - b := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ σ.injective,
      Finset.card_univ, Fintype.card_fin]
  let eC : Fin (m - b) ≃ {r : Fin m // r ∈ Sᶜ} :=
    (Fin.castOrderIso hSc.symm).toEquiv.trans Sᶜ.equivFin.symm
  let f : Fin (b + (m - b)) → Fin m := Fin.addCases (fun k ↦ σ k) (fun r ↦ (eC r).1)
  have hne : ∀ k r, σ k ≠ (eC r).1 := fun k r h ↦
    Finset.mem_compl.mp (eC r).2 (h ▸ Finset.mem_image_of_mem σ (Finset.mem_univ k))
  refine ⟨hbm, Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun a₁ a₂ ↦ Fin.addCases
        (fun k₁ ↦ Fin.addCases (fun k₂ h ↦ congrArg _ (σ.injective (by simpa [f] using h)))
          (fun r₂ h ↦ (hne k₁ r₂ (by simpa [f] using h)).elim) a₂)
        (fun r₁ ↦ Fin.addCases (fun k₂ h ↦ (hne k₂ r₁ (by simpa [f] using h.symm)).elim)
          (fun r₂ h ↦ congrArg _ (eC.injective (Subtype.ext (by simpa [f] using h)))) a₂) a₁,
      by simp only [Fintype.card_fin]; omega⟩),
    fun k ↦ by change f (Fin.castAdd (m - b) k) = _; simp [f]⟩

private lemma finite_etale_fibers {n b : ℕ} {σ' : Fin b ↪ Fin n} {U' : Set (Fin b → ℝ)}
    {ψ' : (Fin b → ℝ) → (Fin n → ℝ)} (hσ' : ∀ u ∈ U', ψ' u ∘ σ' = u)
    {j : Fin (n + 1)} {Q : MvPolynomial (Fin (n + 1)) ℝ}
    (e : Fin (b + (n + 1 - b)) ≃ Fin (n + 1))
    (he_left : ∀ k : Fin b, e (Fin.castAdd (n + 1 - b) k) = j.succAbove (σ' k))
    {C : Set (Fin (b + (n + 1 - b)) → ℝ)}
    (hC_etale : ∀ z ∈ C, (z ∘ e.symm) ∘ j.succAbove ∈ ψ' '' U' ∧
      MvPolynomial.eval (z ∘ e.symm) Q = 0 ∧
      MvPolynomial.eval (z ∘ e.symm) (MvPolynomial.pderiv j Q) ≠ 0)
    (u : Fin b → ℝ) : {v : Fin (n + 1 - b) → ℝ | Fin.append u v ∈ C}.Finite := by
  let r := n + 1 - b
  by_cases hne : {v : Fin r → ℝ | Fin.append u v ∈ C}.Nonempty
  · obtain ⟨v₀, hv₀⟩ := hne
    have hy_eq : ∀ v, Fin.append u v ∈ C → ((Fin.append u v) ∘ e.symm) ∘ j.succAbove = ψ' u := by
      intro v hv; obtain ⟨u₁, hu₁, heq⟩ := (hC_etale _ hv).1
      have : u₁ = u := by
        rw [← hσ' u₁ hu₁, heq]; ext k
        change Fin.append u v (e.symm (j.succAbove (σ' k))) = u k
        rw [← he_left k, Equiv.symm_apply_apply, Fin.append_left]
      exact this ▸ heq.symm
    have hins : ∀ v, Fin.append u v ∈ C →
        Fin.insertNth (α := fun _ ↦ ℝ) j ((Fin.append u v ∘ e.symm) j) (ψ' u) =
          Fin.append u v ∘ e.symm := fun v hv ↦ funext (Fin.succAboveCases j (by simp)
      (fun k ↦ by simp only [Fin.insertNth_apply_succAbove]; exact congrFun (hy_eq v hv).symm k))
    refine ((finite_roots_insertNth_of_pderiv_ne j (ψ' u) Q
        ⟨(Fin.append u v₀ ∘ e.symm) j, by rw [hins v₀ hv₀]; exact (hC_etale _ hv₀).2.2⟩).subset
        (t := (fun v : Fin r → ℝ ↦ (Fin.append u v ∘ e.symm) j) ''
          {v : Fin r → ℝ | Fin.append u v ∈ C}) fun _ ↦ by
      rintro ⟨v, hv, rfl⟩; rw [Set.mem_ofPred_eq,
        hins v hv]; exact (hC_etale _ hv).2.1).of_finite_image
      fun v₁ hv₁ v₂ hv₂ heq_j ↦ by
        have hc : Fin.append u v₁ ∘ e.symm = Fin.append u v₂ ∘ e.symm := funext
          (Fin.succAboveCases j heq_j fun k ↦
            (congrFun (hy_eq v₁ hv₁) k).trans (congrFun (hy_eq v₂ hv₂) k).symm)
        ext k; simpa [Equiv.symm_apply_apply] using congrFun hc (e (Fin.natAdd b k))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact Set.finite_empty

private lemma isRegularBlockWith_of_etale_cell {D : OMinimalStructure} {n b : ℕ}
    {σ' : Fin b ↪ Fin n} {B' : Set (Fin n → ℝ)} (hB' : IsRegularBlockWith D b σ' B')
    {j : Fin (n + 1)} {Q : MvPolynomial (Fin (n + 1)) ℝ}
    (e : Fin (b + (n + 1 - b)) ≃ Fin (n + 1))
    (he_left : ∀ k : Fin b, e (Fin.castAdd (n + 1 - b) k) = j.succAbove (σ' k))
    {τ : CellType (b + (n + 1 - b))} {C : Set (Fin (b + (n + 1 - b)) → ℝ)}
    (hC : D.IsSmoothCell 0 τ C) (hdim : τ.dim = b)
    (hC_etale : ∀ z ∈ C, (z ∘ e.symm) ∘ j.succAbove ∈ B' ∧ MvPolynomial.eval (z ∘ e.symm) Q = 0 ∧
      MvPolynomial.eval (z ∘ e.symm) (MvPolynomial.pderiv j Q) ≠ 0) :
    IsRegularBlockWith D b (σ'.trans ⟨j.succAbove, j.succAbove_right_injective⟩)
      ((fun z : Fin (b + (n + 1 - b)) → ℝ ↦ z ∘ e.symm) '' C) := by
  let r := n + 1 - b
  obtain ⟨_, _, U', ψ', _, _, _, hσ', hψ'_Nash, hB'_eq⟩ := hB'
  have hr_dim := rightSuffix_dim_eq_zero_of_finite_fibers hC
    (finite_etale_fibers hσ' e he_left (hB'_eq ▸ hC_etale))
  have hl_dim : (CellType.leftPrefix (p := b) (n := r) τ).dim = b := by
    have := CellType.dim_leftPrefix_add_rightSuffix (p := b) (n := r) τ; omega
  have hproj_eq : ∀ z : Fin (b + r) → ℝ, ∀ k : Fin b,
      τ.openProj z (Fin.cast hdim.symm k) = z (Fin.castAdd r k) := fun z k ↦ by
    have hap := congrFun
      (CellType.openProj_append (p := b) (n := r) τ (z ∘ Fin.castAdd r) (z ∘ Fin.natAdd b))
      (Fin.castAdd (CellType.rightSuffix (p := b) (n := r) τ).dim (Fin.cast hl_dim.symm k))
    rw [append_split z, Function.comp_apply, Fin.append_left,
      show Fin.cast (CellType.dim_leftPrefix_add_rightSuffix (p := b) (n := r) τ).symm
        (Fin.castAdd (CellType.rightSuffix (p := b) (n := r) τ).dim (Fin.cast hl_dim.symm k)) =
        Fin.cast hdim.symm k from Fin.ext rfl] at hap
    have hcast : ∀ (τ' : CellType b) (_ : τ' = CellType.allBand b) (h' : τ'.dim = b),
        τ'.openProj (z ∘ Fin.castAdd r) (Fin.cast h'.symm k) = z (Fin.castAdd r k) := by
      rintro _ rfl _
      change (z ∘ Fin.castAdd r) ((CellType.allBand b).coordIdx (Fin.cast _ k)) = _
      rw [CellType.coordIdx_allBand]; rfl
    exact hap.trans (hcast _ (CellType.eq_allBand_of_dim_eq _ hl_dim) hl_dim)
  obtain ⟨hUo_raw, Ψ, _, hΨ_cd, hΨ_img, hΨ_inv⟩ := hC.exists_param
  let U : Set (Fin b → ℝ) := {u | u ∘ Fin.cast hdim ∈ τ.openProj '' C}
  have hcont_f : Continuous (fun u : Fin b → ℝ ↦ u ∘ Fin.cast hdim) :=
    continuous_pi fun i ↦ continuous_apply (Fin.cast hdim i)
  have hU_open : IsOpen U := hUo_raw.preimage hcont_f
  let ψ : (Fin b → ℝ) → (Fin (n + 1) → ℝ) := fun u ↦ Ψ (u ∘ Fin.cast hdim) ∘ e.symm
  have hψ_σ : ∀ u ∈ U, ψ u ∘ (σ'.trans ⟨j.succAbove, j.succAbove_right_injective⟩) = u := by
    intro u hu; ext k; change Ψ (u ∘ Fin.cast hdim) (e.symm (j.succAbove (σ' k))) = u k
    rw [← he_left k, Equiv.symm_apply_apply, ← hproj_eq (Ψ (u ∘ Fin.cast hdim)) k, (hΨ_img _ hu).2]
    rfl
  have hψ_eq_ψ' : ∀ u ∈ U, u ∈ U' ∧ ψ u ∘ j.succAbove = ψ' u := fun u hu ↦ by
    obtain ⟨u₁, hu₁, heq⟩ := hB'_eq ▸ (hC_etale _ (hΨ_img _ hu).1).1
    have : u₁ = u := by rw [← hσ' u₁ hu₁, heq]; exact hψ_σ u hu
    subst this; exact ⟨hu₁, heq.symm⟩
  refine ⟨(image_comp_equiv e C).symm ▸ hC.isDefinable.preimage_coord e,
    hC.isConnected.image _ (continuous_pi fun i ↦ continuous_apply (e.symm i)).continuousOn,
    U, ψ, hU_open, ?_, (IsDefinable.image_map (CellType.isDefinableMap_openProj D τ hC.isDefinable)
      hC.isDefinable subset_rfl).preimage_coord _, hψ_σ, fun u hu i ↦ ?_, ?_⟩
  · rw [show U = (fun v : Fin τ.dim → ℝ ↦ v ∘ (finCongr hdim).symm) '' (τ.openProj '' C) from
      (image_comp_equiv (finCongr hdim) _).symm]
    exact hC.isPathConnected_openProj_image.isConnected.image _
      (continuous_pi fun i ↦ continuous_apply ((finCongr hdim).symm i)).continuousOn
  · have huU' := (hψ_eq_ψ' u hu).1
    refine Fin.succAboveCases j ?_ (fun k ↦ (hψ'_Nash u huU' k).congr
      (by filter_upwards [hU_open.mem_nhds hu] with v hv
          exact congrFun (hψ_eq_ψ' v hv).2.symm k)) i
    let g : (Fin b → ℝ) → ℝ := fun v ↦ ψ v j
    let f : (Fin b ⊕ Unit → ℝ) → ℝ := fun p ↦
      MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j (p (Sum.inr ())) (ψ' (p ∘ Sum.inl))) Q
    have hf_Nash : TauCeti.IsNashAt f (Sum.elim u (fun _ ↦ g u)) :=
      (MvPolynomial.isNashAt_eval Q).comp fun idx ↦ Fin.succAboveCases j
        (by simpa using TauCeti.isNashAt_apply (Sum.inr ())) (fun k ↦ by
          simpa [Function.comp_def] using TauCeti.IsNashAt.comp
            (g := fun p : Fin b ⊕ Unit → ℝ ↦ p ∘ Sum.inl) (f := fun v : Fin b → ℝ ↦ ψ' v k)
            (x := Sum.elim u (fun _ ↦ g u)) (by simpa [Function.comp_def] using hψ'_Nash u huU' k)
            (fun a ↦ TauCeti.isNashAt_apply (Sum.inl a))) idx
    have hins : ∀ v ∈ U, Fin.insertNth (α := fun _ ↦ ℝ) j (g v) (ψ' v) = ψ v := fun v hv ↦
      funext (Fin.succAboveCases j (by simp [g]) (fun k ↦ by
        simp only [Fin.insertNth_apply_succAbove]; exact congrFun (hψ_eq_ψ' v hv).2.symm k))
    refine hf_Nash.implicit (((continuous_apply j).comp_continuousOn ((continuous_pi fun a ↦
      continuous_apply (e.symm a)).comp_continuousOn (hΨ_cd.continuousOn.comp hcont_f.continuousOn
        fun _ hv ↦ hv))).continuousAt (hU_open.mem_nhds hu)) ?_ ?_
    · filter_upwards [hU_open.mem_nhds hu] with v hv
      change MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j (g v) (ψ' v)) Q = 0
      rw [hins v hv]; exact (hC_etale _ (hΨ_img _ hv).1).2.1
    · change deriv (fun t : ℝ ↦ MvPolynomial.eval (Fin.insertNth (α := fun _ ↦ ℝ) j t (ψ' u)) Q)
        (g u) ≠ 0
      rw [(hasDerivAt_eval_insertNth j (ψ' u) (g u) Q).deriv, hins u hu]
      exact (hC_etale _ (hΨ_img _ hu).1).2.2
  · ext x; simp only [Set.mem_image]
    refine ⟨fun ⟨z, hzC, hzx⟩ ↦ ⟨fun k ↦ τ.openProj z (Fin.cast hdim.symm k), ?_, ?_⟩,
      fun ⟨u, huU, hux⟩ ↦ ⟨Ψ (u ∘ Fin.cast hdim), (hΨ_img _ huU).1, hux⟩⟩
    · exact (by funext _; simp : (fun k ↦ τ.openProj z (Fin.cast hdim.symm k)) ∘ Fin.cast hdim =
        τ.openProj z).symm ▸ Set.mem_image_of_mem _ hzC
    · simp [ψ, show (fun k ↦ τ.openProj z (Fin.cast hdim.symm k)) ∘ Fin.cast hdim = τ.openProj z by
        funext _; simp, hΨ_inv z hzC, hzx]

private lemma lift_etale_family {D : OMinimalStructure} {P n b : ℕ}
    {σ' : Fin b ↪ Fin n} {W' : Set (Fin (P + n) → ℝ)}
    (hW' : IsDefinableBlockFamilyWith D b σ' W')
    (j : Fin (n + 1)) (Q_fam : (Fin P → ℝ) → MvPolynomial (Fin (n + 1)) ℝ)
    {E : Set (Fin (P + (n + 1)) → ℝ)} (hE_def : D.IsDefinable E)
    (hE_sub : ∀ (w : Fin P → ℝ) (x : Fin (n + 1) → ℝ), Fin.append w x ∈ E →
      Fin.append w (x ∘ j.succAbove) ∈ W' ∧ MvPolynomial.eval x (Q_fam w) = 0 ∧
        MvPolynomial.eval x (MvPolynomial.pderiv j (Q_fam w)) ≠ 0) :
    ∃ (K : ℕ) (W : Fin K → Set (Fin (P + (n + 1)) → ℝ)) (R : Set (Fin (P + (n + 1)) → ℝ)),
      (∀ k : Fin K, W k ⊆ E ∧ IsDefinableBlockFamilyWith D b
        (σ'.trans ⟨j.succAbove, j.succAbove_right_injective⟩) (W k)) ∧
      D.IsDefinable R ∧ R ⊆ E ∧
      (∀ (w : Fin P → ℝ) (τ : CellType (n + 1)) (C : Set (Fin (n + 1) → ℝ)),
        D.IsSmoothCell 0 τ C → C ⊆ {x | Fin.append w x ∈ R} → τ.dim < b) ∧
      E = (⋃ k : Fin K, W k) ∪ R := by
  obtain ⟨_, e, he_left⟩ := exists_equiv_embed (σ'.trans ⟨j.succAbove, j.succAbove_right_injective⟩)
  let r := n + 1 - b
  let permIdx : Fin (P + (n + 1)) → Fin (P + (b + r)) :=
    Fin.addCases (Fin.castAdd (b + r)) (fun i ↦ Fin.natAdd P (e.symm i))
  let unpermIdx : Fin (P + (b + r)) → Fin (P + (n + 1)) :=
    Fin.addCases (Fin.castAdd (n + 1)) (fun i ↦ Fin.natAdd P (e i))
  have hpu : ∀ z : Fin (P + (n + 1)) → ℝ, (z ∘ unpermIdx) ∘ permIdx = z := fun _ ↦
    funext (Fin.addCases (fun _ ↦ by simp [permIdx, unpermIdx])
      (fun _ ↦ by simp [permIdx, unpermIdx]))
  have hcomp_p : ∀ (w : Fin P → ℝ) (y : Fin (b + r) → ℝ),
      Fin.append w y ∘ permIdx = Fin.append w (y ∘ e.symm) := fun _ _ ↦
    funext (Fin.addCases (fun _ ↦ by simp [permIdx, Fin.append_left])
      (fun _ ↦ by simp [permIdx, Fin.append_right]))
  have hcomp_u : ∀ (w : Fin P → ℝ) (x : Fin (n + 1) → ℝ),
      Fin.append w x ∘ unpermIdx = Fin.append w (x ∘ e) := fun w x ↦
    funext (Fin.addCases (fun a ↦ by
        change Fin.append w x (unpermIdx (Fin.castAdd (b + r) a)) = _
        rw [Fin.append_left]; dsimp only [unpermIdx]; rw [Fin.addCases_left, Fin.append_left])
      (fun a ↦ by
        change Fin.append w x (unpermIdx (Fin.natAdd P a)) = _
        rw [Fin.append_right]; dsimp only [unpermIdx]; rw [Fin.addCases_right, Fin.append_right]
        rfl))
  let Ee : Set (Fin (P + (b + r)) → ℝ) := {z | z ∘ permIdx ∈ E}
  classical
  obtain ⟨𝒟, h𝒟_part, h𝒟_compat⟩ := exists_cellPartition_smooth_nat (D := D) 1 {Ee}
    (fun S hS ↦ by simpa [Finset.mem_singleton.mp hS] using hE_def.preimage_coord permIdx)
  let 𝒟_eq := (𝒟.filter fun C ↦ C ⊆ Ee).filter fun C ↦ ∃ τ : CellType (P + (b + r)),
    D.IsSmoothCell 1 τ C ∧ (CellType.rightSuffix (p := P) (n := b + r) τ).dim = b
  let 𝒟_lt := (𝒟.filter fun C ↦ C ⊆ Ee).filter fun C ↦ ∃ τ : CellType (P + (b + r)),
    D.IsSmoothCell 1 τ C ∧ (CellType.rightSuffix (p := P) (n := b + r) τ).dim < b
  have hfiber_et : ∀ {C}, C ⊆ Ee → ∀ w y, Fin.append w y ∈ C →
      Fin.append w ((y ∘ e.symm) ∘ j.succAbove) ∈ W' ∧
        MvPolynomial.eval (y ∘ e.symm) (Q_fam w) = 0 ∧
        MvPolynomial.eval (y ∘ e.symm) (MvPolynomial.pderiv j (Q_fam w)) ≠ 0 :=
    fun hCE w y hy ↦ hE_sub w (y ∘ e.symm) (hcomp_p w y ▸ hCE hy)
  let eEq := 𝒟_eq.equivFin
  let W (k : Fin 𝒟_eq.card) : Set (Fin (P + (n + 1)) → ℝ) := {z | z ∘ unpermIdx ∈ (eEq.symm k).1}
  let R : Set (Fin (P + (n + 1)) → ℝ) := {z | z ∘ unpermIdx ∈ ⋃ C ∈ 𝒟_lt, C}
  refine ⟨𝒟_eq.card, W, R, ?_, (IsDefinable.biUnion_finset 𝒟_lt fun C hC ↦
      let ⟨_, _, hc, _⟩ := Finset.mem_filter.mp hC; hc.isDefinable).preimage_coord unpermIdx,
    fun z hz ↦ let ⟨_, hC_lt, hzC⟩ := Set.mem_iUnion₂.mp hz
      hpu z ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hC_lt).1).2 hzC, ?_, ?_⟩
  · intro k; obtain ⟨hCE, τ, hC_cell, hdim⟩ := Finset.mem_filter.mp (eEq.symm k).2
    have hCE_sub := (Finset.mem_filter.mp hCE).2
    refine ⟨fun z hz ↦ hpu z ▸ hCE_sub hz, hC_cell.isDefinable.preimage_coord unpermIdx,
      fun w ⟨x₀, hx₀⟩ ↦ ?_⟩
    have hx₀' : Fin.append w (x₀ ∘ e) ∈ (eEq.symm k).1 := by
      have h1 : Fin.append w x₀ ∘ unpermIdx ∈ (eEq.symm k).1 := hx₀; rwa [hcomp_u] at h1
    have hB' := hW'.2 w ⟨x₀ ∘ j.succAbove, by
      simpa [Function.comp_assoc] using (hfiber_et hCE_sub w (x₀ ∘ e) hx₀').1⟩
    rw [show {x : Fin (n + 1) → ℝ | Fin.append w x ∈ W k} =
      (fun y : Fin (b + r) → ℝ ↦ y ∘ e.symm) '' {y | Fin.append w y ∈ (eEq.symm k).1} by
      rw [image_comp_equiv]; ext x; simp [W, hcomp_u]]
    exact isRegularBlockWith_of_etale_cell hB' e he_left
      ((hC_cell.of_le (Nat.zero_le 1)).fiber_left w ⟨x₀ ∘ e, hx₀'⟩) hdim (hfiber_et hCE_sub w)
  · intro w τ C hC hCR; by_cases hb0 : b = 0
    · subst hb0; obtain ⟨x, hxC⟩ := hC.nonempty; obtain ⟨S, hS, _⟩ := Set.mem_iUnion₂.mp (hCR hxC)
      obtain ⟨_, _, _, hlt⟩ := Finset.mem_filter.mp hS; omega
    · have hU_def : D.IsDefinable (⋃ S ∈ 𝒟_lt, S) := IsDefinable.biUnion_finset 𝒟_lt fun S hS ↦
        let ⟨_, _, hc, _⟩ := Finset.mem_filter.mp hS; hc.isDefinable
      have hle := hasFiberDimLe_iff.mp ((hasFiberDimLe_biUnion_cells_lt 𝒟_lt fun S hS ↦
          (Finset.mem_filter.mp hS).2).image_of_isDefinableMap
        (f := fun z i ↦ z (Fin.natAdd P (e.symm i)))
        ⟨hU_def, fun i ↦ IsDefinableFun.proj hU_def (Fin.natAdd P (e.symm i))⟩)
        w τ C hC fun x hxC ↦ by
          simp only [Set.mem_ofPred_eq, append_comp_castAdd, append_comp_natAdd]
          refine ⟨x ∘ e, ?_, funext fun _ ↦ by simp⟩
          have h1 : Fin.append w x ∘ unpermIdx ∈ ⋃ S ∈ 𝒟_lt, S := hCR hxC; rwa [hcomp_u] at h1
      omega
  · ext z; simp only [Set.mem_union, Set.mem_iUnion, W, R, Set.mem_ofPred_eq]
    refine ⟨fun hzE ↦ ?_, fun h ↦ h.elim
      (fun ⟨k, hzk⟩ ↦ hpu z ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp (eEq.symm k).2).1).2 hzk)
      (fun ⟨_, hC_lt, hzC⟩ ↦ hpu z ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hC_lt).1).2 hzC)⟩
    obtain ⟨C, hC𝒟, hCE, hzC⟩ := exists_cell_subset_of_compat h𝒟_part h𝒟_compat
      (Finset.mem_singleton_self Ee) (show (z ∘ unpermIdx) ∘ permIdx ∈ E by rwa [hpu])
    obtain ⟨τ, hC_cell⟩ := h𝒟_part.1 C hC𝒟; obtain ⟨z₀, hz₀⟩ := hC_cell.nonempty
    let w₀ := z₀ ∘ Fin.castAdd (b + r); let y₀ := z₀ ∘ Fin.natAdd P
    have hy₀C : Fin.append w₀ y₀ ∈ C := by rwa [append_split z₀]
    obtain ⟨_, _, _, _, _, _, _, hσ', _, hB'_eq⟩ :=
      hW'.2 w₀ ⟨(y₀ ∘ e.symm) ∘ j.succAbove, (hfiber_et hCE w₀ y₀ hy₀C).1⟩
    have hr0 := rightSuffix_dim_eq_zero_of_finite_fibers
      ((hC_cell.of_le (Nat.zero_le 1)).fiber_left w₀ ⟨y₀, hy₀C⟩)
      (finite_etale_fibers hσ' e he_left fun y hy ↦
        let h1 := hfiber_et hCE w₀ y hy; ⟨hB'_eq ▸ h1.1, h1.2⟩)
    have hsum := CellType.dim_leftPrefix_add_rightSuffix (p := b) (n := r)
      (CellType.rightSuffix (p := P) (n := b + r) τ)
    have hle :=
      (CellType.leftPrefix (p := b) (n := r) (CellType.rightSuffix (p := P) (n := b + r) τ)).dim_le
    by_cases hdim_eq : (CellType.rightSuffix (p := P) (n := b + r) τ).dim = b
    · exact Or.inl ⟨eEq ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC𝒟, hCE⟩, τ, hC_cell,
        hdim_eq⟩⟩, by simpa using hzC⟩
    · exact Or.inr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC𝒟, hCE⟩, τ, hC_cell,
        by omega⟩, hzC⟩

/-- **Étale Nash lift of a regular Nash block.**
Let $B' \subseteq \mathbb{R}^n$ be a $b$-dimensional `D`-definable regular Nash block,
$j \in \mathrm{Fin}\, (n + 1)$, and $Q \in \mathbb{R}[X_0, \dots, X_n]$. Every `D`-definable
subset $E \subseteq \{x \in \mathbb{R}^{n+1} : x \circ j.\mathrm{succAbove} \in B',\,
Q(x) = 0,\, (\partial_j Q)(x) \ne 0\}$ decomposes into finitely many $b$-dimensional regular Nash
blocks contained in $E$ together with a `D`-definable remainder $R \subseteq E$ containing no
$C^0$ cell of dimension $\ge b$ (and $R = \emptyset$ when $b = 0$). -/
theorem IsRegularBlock.lift_etale {D : OMinimalStructure} {n b : ℕ} {B' : Set (Fin n → ℝ)}
    (hB' : IsRegularBlock D b B') (j : Fin (n + 1)) (Q : MvPolynomial (Fin (n + 1)) ℝ)
    {E : Set (Fin (n + 1) → ℝ)} (hE_def : D.IsDefinable E)
    (hE_sub : ∀ x ∈ E, x ∘ j.succAbove ∈ B' ∧ MvPolynomial.eval x Q = 0 ∧
      MvPolynomial.eval x (MvPolynomial.pderiv j Q) ≠ 0) :
    ∃ (ℬ : Finset (Set (Fin (n + 1) → ℝ))) (R : Set (Fin (n + 1) → ℝ)),
      (∀ B ∈ ℬ, B ⊆ E ∧ IsRegularBlock D b B) ∧ D.IsDefinable R ∧ R ⊆ E ∧
      (∀ (τ : CellType (n + 1)) (C : Set (Fin (n + 1) → ℝ)),
        D.IsSmoothCell 0 τ C → C ⊆ R → τ.dim < b) ∧
      E = (⋃ B ∈ ℬ, B) ∪ R := by
  obtain ⟨hB'_def, hB'_conn, σ', U', ψ', hU'⟩ := isRegularBlock_iff.mp hB'
  let W' : Set (Fin (0 + n) → ℝ) := {z | z ∘ Fin.natAdd 0 ∈ B'}
  have hW' : IsDefinableBlockFamilyWith D b σ' W' := ⟨hB'_def.preimage_coord _, fun w _ ↦ by
    have heq : {y : Fin n → ℝ | Fin.append w y ∈ W'} = B' := by
      ext y; change Fin.append w y ∘ Fin.natAdd 0 ∈ B' ↔ y ∈ B'; rw [append_comp_natAdd]
    exact heq ▸ ⟨hB'_def, hB'_conn, U', ψ', hU'⟩⟩
  obtain ⟨K, W, R0, hW, hR0_def, hR0_sub, hR0_dim, hE0_eq⟩ :=
    lift_etale_family hW' j (fun _ ↦ Q) (hE_def.preimage_coord (Fin.natAdd 0)) fun w x hx ↦ by
      have h1 : Fin.append w x ∘ Fin.natAdd 0 ∈ E := hx; rw [append_comp_natAdd] at h1
      exact ⟨by change Fin.append w (x ∘ j.succAbove) ∘ Fin.natAdd 0 ∈ B'
                rw [append_comp_natAdd]; exact (hE_sub x h1).1, (hE_sub x h1).2⟩
  let sl (S : Set (Fin (0 + (n + 1)) → ℝ)) : Set (Fin (n + 1) → ℝ) :=
    {x | Fin.append Fin.elim0 x ∈ S}
  classical
  have hmemE : ∀ x : Fin (n + 1) → ℝ,
      Fin.append Fin.elim0 x ∈ ({z | z ∘ Fin.natAdd 0 ∈ E} : Set _) ↔ x ∈ E := fun x ↦ by
    change Fin.append Fin.elim0 x ∘ Fin.natAdd 0 ∈ E ↔ x ∈ E; rw [append_comp_natAdd]
  refine ⟨(Finset.univ.filter fun k : Fin K ↦ (sl (W k)).Nonempty).image fun k ↦ sl (W k), sl R0,
    fun B hB ↦ ?_, hR0_def.fiber_left _, fun x hx ↦ (hmemE x).mp (hR0_sub hx), hR0_dim Fin.elim0,
      ?_⟩
  · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hd, hc, U, ψ, hU⟩ := (hW k).2.2 Fin.elim0 (Finset.mem_filter.mp hk).2
    exact ⟨fun x hx ↦ (hmemE x).mp ((hW k).1 hx), isRegularBlock_iff.mpr ⟨hd, hc, _, U, ψ, hU⟩⟩
  · ext x; simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, sl, Set.mem_ofPred_eq]
    refine ⟨fun hxE ↦ ?_, fun h ↦ h.elim (fun ⟨_, ⟨k, _, rfl⟩, hxk⟩ ↦ (hmemE x).mp ((hW k).1 hxk))
      (fun hxR ↦ (hmemE x).mp (hR0_sub hxR))⟩
    have hx0 := (hmemE x).mpr hxE; rw [hE0_eq] at hx0
    exact hx0.elim (fun h ↦ let ⟨k, hxk⟩ := Set.mem_iUnion.mp h
        Or.inl ⟨sl (W k), ⟨k, ⟨x, hxk⟩, rfl⟩, hxk⟩) Or.inr

/-! ### Section 3: Boundedness Reduction `ℝ^n → (0, 1)^n` -/

private def quadrant (n : ℕ) (s : Fin n → Bool) : Set (Fin n → ℝ) :=
  {x | ∀ i : Fin n, if s i = false then |x i| ≤ 1 else 1 < |x i|}

private noncomputable def boundMap {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if s i = false then (x i + 2) / 4 else ((x i)⁻¹ + 2) / 4

private noncomputable def unboundMap {n : ℕ} (s : Fin n → Bool) (y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ if s i = false then 4 * y i - 2 else (4 * y i - 2)⁻¹

private lemma boundMap_mem_posUnitCube {n : ℕ} {s : Fin n → Bool} {x : Fin n → ℝ}
    (hx : x ∈ quadrant n s) : boundMap s x ∈ posUnitCube n :=
  mem_posUnitCube_iff.mpr fun i ↦ by
    have hi := hx i; cases hsi : s i <;> simp only [boundMap, hsi, Bool.true_eq_false,
      ↓reduceIte] at hi ⊢
    · rw [abs_le] at hi; constructor <;> linarith
    · obtain ⟨h1, h2⟩ := abs_lt.mp (by rw [abs_inv]; exact inv_lt_one_of_one_lt₀ hi : |(x i)⁻¹| < 1)
      constructor <;> linarith

private lemma unboundMap_boundMap {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) :
    unboundMap s (boundMap s x) = x := funext fun i ↦ by
  cases h : s i <;> simp only [unboundMap, boundMap, h, Bool.true_eq_false, ↓reduceIte]
  · ring
  · rw [show 4 * (((x i)⁻¹ + 2) / 4) - 2 = (x i)⁻¹ by ring]; exact inv_inv _

private lemma boundMap_unboundMap {n : ℕ} (s : Fin n → Bool) (y : Fin n → ℝ) :
    boundMap s (unboundMap s y) = y := funext fun i ↦ by
  cases h : s i <;> simp only [boundMap, unboundMap, h, Bool.true_eq_false, ↓reduceIte, inv_inv] <;>
    ring

private lemma isDefinable_quadrant (D : OMinimalStructure) (n : ℕ) (s : Fin n → Bool) :
    D.IsDefinable (quadrant n s) := by
  rw [show quadrant n s = ⋂ i : Fin n,
      {x : Fin n → ℝ | if s i = false then |x i| ≤ 1 else 1 < |x i|} by ext; simp [quadrant]]
  refine IsDefinable.iInter_fin fun i ↦ ?_; cases hsi : s i
  · exact ((IsDefinable.const_le_coord D (-1) i).inter (IsDefinable.coord_le_const D i 1)).of_eq
      (Set.ext fun x ↦ by simp [abs_le])
  · exact ((IsDefinable.coord_lt_const D i (-1)).union (IsDefinable.const_lt_coord D 1 i)).of_eq
      (Set.ext fun x ↦ by simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs, lt_neg,
        Bool.true_eq_false, ↓reduceIte]; tauto)

private lemma isDefinableMap_boundMap (D : OMinimalStructure) (n : ℕ) (s : Fin n → Bool) :
    D.IsDefinableMap (quadrant n s) (boundMap s) :=
  have hQ := isDefinable_quadrant D n s
  ⟨hQ, fun i ↦ by
    cases hsi : s i <;> simp only [boundMap, hsi, Bool.true_eq_false, ↓reduceIte]
    · exact ((IsDefinableFun.proj hQ i).add (IsDefinableFun.const hQ 2)).div
        (IsDefinableFun.const hQ 4) fun _ _ ↦ by norm_num
    · exact (((IsDefinableFun.proj hQ i).inv fun x hx h0 ↦ by
          have h1 := hx i; simp [hsi, h0] at h1; linarith).add
        (IsDefinableFun.const hQ 2)).div (IsDefinableFun.const hQ 4) fun _ _ ↦ by norm_num⟩

private lemma isDefinableMap_unboundMap (D : OMinimalStructure) (n : ℕ) (s : Fin n → Bool)
    {A : Set (Fin n → ℝ)} (hA : D.IsDefinable A)
    (hA_ne : ∀ y ∈ A, ∀ i : Fin n, s i = true → 4 * y i - 2 ≠ 0) :
    D.IsDefinableMap A (unboundMap s) := ⟨hA, fun i ↦ by
  have hlin := ((IsDefinableFun.const hA 4).mul (IsDefinableFun.proj hA i)).sub
    (IsDefinableFun.const hA 2)
  cases hsi : s i
  · simpa only [unboundMap, hsi, ↓reduceIte] using hlin
  · simpa only [unboundMap, hsi, Bool.true_eq_false, ↓reduceIte] using
      hlin.inv fun y hy ↦ hA_ne y hy i hsi⟩

private lemma absMulHeight₁_affine_rat_le {q : ℚ} {T : ℝ}
    (hht : NumberField.absMulHeight₁ (q : ℝ) ≤ T) :
    NumberField.absMulHeight₁ (((q + 2) / 4 : ℚ) : ℝ) ≤ 8 * T := by
  rw [NumberField.absMulHeight₁_ratCast, Rat.mulHeight₁_eq_max, Nat.cast_max] at hht ⊢
  obtain ⟨hnum_le, hden_le⟩ := max_le_iff.mp hht
  let r : ℚ := (q + 2) / 4; let a : ℤ := q.num + 2 * (q.den : ℤ); let b : ℕ := 4 * q.den
  have hb_pos : 0 < b := by have := q.den_pos; omega
  have hr_eq : r = (a : ℚ) / (b : ℚ) := by
    dsimp only [r, a, b]; have : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    conv_lhs => rw [← q.num_div_den]
    push_cast; field_simp
  have hcross : r.num.natAbs * b = a.natAbs * r.den := by
    have hcz : r.num * (b : ℤ) = a * (r.den : ℤ) := by
      exact_mod_cast (div_eq_div_iff (Nat.cast_ne_zero.mpr r.den_pos.ne')
        (Nat.cast_ne_zero.mpr hb_pos.ne')).mp (r.num_div_den.trans hr_eq)
    simpa [Int.natAbs_mul] using congrArg Int.natAbs hcz
  have hden_le_b : r.den ≤ b :=
    Nat.le_of_dvd hb_pos (r.reduced.symm.dvd_of_dvd_mul_left ⟨a.natAbs, by linarith⟩)
  have hnum_le_a : r.num.natAbs ≤ a.natAbs := by
    by_cases ha0 : a.natAbs = 0
    · rcases mul_eq_zero.mp (by rw [hcross, ha0, zero_mul] : r.num.natAbs * b = 0) with h | h <;>
        omega
    · exact Nat.le_of_dvd (Nat.pos_of_ne_zero ha0) (r.reduced.dvd_of_dvd_mul_right ⟨b, by linarith⟩)
  have ha_le : (a.natAbs : ℝ) ≤ (q.num.natAbs : ℝ) + 2 * (q.den : ℝ) := by
    exact_mod_cast (Int.natAbs_add_le _ _).trans (by simp [Int.natAbs_mul])
  exact max_le ((by exact_mod_cast hnum_le_a : (r.num.natAbs : ℝ) ≤ a.natAbs).trans (by linarith))
    ((by exact_mod_cast hden_le_b : (r.den : ℝ) ≤ b).trans (by dsimp only [b]; push_cast; linarith))

private lemma boundMap_mem_rationalPoints {n : ℕ} {s : Fin n → Bool} {T : ℝ}
    {x : Fin n → ℝ} (hx_rat : x ∈ Real.rationalPoints Set.univ T) :
    boundMap s x ∈ Real.rationalPoints Set.univ (8 * T) :=
  Real.mem_rationalPoints_iff.mpr ⟨Set.mem_univ _, fun i ↦ by
    obtain ⟨⟨q, hqi⟩, hht⟩ := (Real.mem_rationalPoints_iff.mp hx_rat).2 i
    cases hsi : s i
    · have heq : boundMap s x i = (((q + 2) / 4 : ℚ) : ℝ) := by
        simp only [boundMap, hsi, ↓reduceIte, hqi]; push_cast; ring
      exact ⟨⟨(q + 2) / 4, heq⟩, heq ▸ absMulHeight₁_affine_rat_le (hqi ▸ hht)⟩
    · have heq : boundMap s x i = (((q⁻¹ + 2) / 4 : ℚ) : ℝ) := by
        simp only [boundMap, hsi, Bool.true_eq_false, ↓reduceIte, hqi]; push_cast; ring
      exact ⟨⟨(q⁻¹ + 2) / 4, heq⟩, heq ▸ absMulHeight₁_affine_rat_le
        (by simpa only [Rat.cast_inv, NumberField.absMulHeight₁_inv] using hqi ▸ hht)⟩⟩

private lemma isNashAt_boundMap {n : ℕ} (s : Fin n → Bool) {v : Fin n → ℝ} (k : Fin n)
    (hk : s k = true → v k ≠ 0) : TauCeti.IsNashAt (fun t ↦ boundMap s t k) v := by
  cases hsk : s k <;> simp only [boundMap, hsk, Bool.true_eq_false, ↓reduceIte]
  · exact ((TauCeti.isNashAt_apply k).add (TauCeti.isNashAt_const 2)).div
      (TauCeti.isNashAt_const 4) (by norm_num)
  · exact (((TauCeti.isNashAt_apply k).inv (hk hsk)).add (TauCeti.isNashAt_const 2)).div
      (TauCeti.isNashAt_const 4) (by norm_num)

private lemma isNashAt_unboundMap {n : ℕ} (s : Fin n → Bool) {y : Fin n → ℝ} (i : Fin n)
    (hi : s i = true → 4 * y i - 2 ≠ 0) : TauCeti.IsNashAt (fun t ↦ unboundMap s t i) y := by
  have hlin : TauCeti.IsNashAt (fun t : Fin n → ℝ ↦ 4 * t i - 2) y :=
    ((TauCeti.isNashAt_const 4).mul (TauCeti.isNashAt_apply i)).sub (TauCeti.isNashAt_const 2)
  cases hsi : s i
  · simpa only [unboundMap, hsi, ↓reduceIte] using hlin
  · simp only [unboundMap, hsi, Bool.true_eq_false, ↓reduceIte]; exact hlin.inv (hi hsi)

private lemma isRegularBlockWith_unboundMap {D : OMinimalStructure} {n b : ℕ}
    {s : Fin n → Bool} {σ : Fin b ↪ Fin n} {B : Set (Fin n → ℝ)}
    (hB : IsRegularBlockWith D b σ B)
    (hB_ne : ∀ y ∈ B, ∀ i : Fin n, s i = true → 4 * y i - 2 ≠ 0) :
    IsRegularBlockWith D b σ (unboundMap s '' B) := by
  obtain ⟨hB_def, hB_conn, U, ψ, hUo, hUc, hUd, hσ, hψN, hB_eq⟩ := hB
  let sσ : Fin b → Bool := fun k ↦ s (σ k)
  let W_dom := {v : Fin b → ℝ | ∀ k, sσ k = true → v k ≠ 0}
  have hU_ne : ∀ u ∈ U, ∀ k : Fin b, sσ k = true → 4 * u k - 2 ≠ 0 := fun u hu k hk ↦ by
    simpa only [show ψ u (σ k) = u k from congrFun (hσ u hu) k] using
      hB_ne (ψ u) (hB_eq ▸ Set.mem_image_of_mem ψ hu) (σ k) hk
  have hW_open : IsOpen W_dom := by
    rw [show W_dom = ⋂ k : Fin b, {v : Fin b → ℝ | sσ k = true → v k ≠ 0} by ext; simp [W_dom]]
    exact isOpen_iInter_of_finite fun k ↦ by
      by_cases hk : sσ k =
        true <;> [simpa [hk] using isOpen_ne.preimage (continuous_apply k); simp [hk]]
  have hU'_eq : unboundMap sσ '' U = W_dom ∩ boundMap sσ ⁻¹' U := by
    ext v; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    refine ⟨fun ⟨u, hu, huv⟩ ↦ huv ▸ ⟨fun k hk ↦ ?_, by rwa [boundMap_unboundMap]⟩,
      fun ⟨_, hvU⟩ ↦ ⟨boundMap sσ v, hvU, unboundMap_boundMap sσ v⟩⟩
    simp only [unboundMap, hk, Bool.true_eq_false, ↓reduceIte]; exact inv_ne_zero (hU_ne u hu k hk)
  refine ⟨IsDefinable.image_map (isDefinableMap_unboundMap D n s hB_def hB_ne) hB_def subset_rfl,
    hB_conn.image _ (continuousOn_pi.mpr fun i y hy ↦
      (isNashAt_unboundMap s i (hB_ne y hy i)).analyticAt.continuousAt.continuousWithinAt),
    unboundMap sσ '' U, fun v ↦ unboundMap s (ψ (boundMap sσ v)),
    hU'_eq ▸ (continuousOn_pi.mpr fun k v (hv : v ∈ W_dom) ↦
      (isNashAt_boundMap sσ k (hv k)).analyticAt.continuousAt.continuousWithinAt
      ).isOpen_inter_preimage hW_open hUo,
    hUc.image _ (continuousOn_pi.mpr fun k u hu ↦
      (isNashAt_unboundMap sσ k (hU_ne u hu k)).analyticAt.continuousAt.continuousWithinAt),
    IsDefinable.image_map (isDefinableMap_unboundMap D b sσ hUd hU_ne) hUd subset_rfl,
    fun v hv ↦ by
      obtain ⟨_, hvU⟩ := hU'_eq ▸ hv; ext k
      simpa only [Function.comp_apply, unboundMap, show ψ (boundMap sσ v) (σ k) = boundMap sσ v k
        from congrFun (hσ _ hvU) k] using congrFun (unboundMap_boundMap sσ v) k,
    fun v hv i ↦ by
      obtain ⟨hvW, hvU⟩ := hU'_eq ▸ hv
      exact (isNashAt_unboundMap s i (hB_ne _ (hB_eq ▸ Set.mem_image_of_mem ψ hvU) i)).comp
        fun j ↦ (hψN (boundMap sσ v) hvU j).comp fun k ↦ isNashAt_boundMap sσ k (hvW k),
    by rw [hB_eq]; ext x; simp only [Set.mem_image]
       exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hx⟩ ↦ ⟨unboundMap sσ u, ⟨u, hu, rfl⟩,
           by simpa [boundMap_unboundMap] using hx⟩,
         fun ⟨_, ⟨u, hu, rfl⟩, hx⟩ ↦ ⟨ψ u, ⟨u, hu, rfl⟩, by simpa [boundMap_unboundMap] using hx⟩⟩⟩

/-! ### Section 4: Pila–Wilkie Regular Nash Block Family Theorem -/

private lemma card_biUnion_le_mul {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → Finset β)
    {M : ℝ} (hM : ∀ a ∈ s, ((f a).card : ℝ) ≤ M) :
    ((s.biUnion f).card : ℝ) ≤ (s.card : ℝ) * M :=
  (by exact_mod_cast Finset.card_biUnion_le : ((s.biUnion f).card : ℝ) ≤
    ∑ a ∈ s, ((f a).card : ℝ)).trans <| (Finset.sum_le_sum hM).trans_eq <| by
      rw [Finset.sum_const, nsmul_eq_mul]

private def HasBlockFamilyCoverWith (D : OMinimalStructure) {p n : ℕ} (m : ℕ)
    (Z : Set (Fin (p + n) → ℝ)) (ε : ℝ) : Prop :=
  ∃ (C : ℝ) (J : ℕ) (b : Fin J → ℕ) (σ : ∀ idx : Fin J, Fin (b idx) ↪ Fin n)
    (q : Fin J → ℕ) (W : ∀ idx : Fin J, Set (Fin ((p + q idx) + n) → ℝ)),
    0 < C ∧ (∀ idx : Fin J, b idx ≤ m) ∧
    (∀ idx : Fin J, IsDefinableBlockFamilyWith D (b idx) (σ idx) (W idx)) ∧
    (∀ (idx : Fin J) (w : Fin p → ℝ) (u : Fin (q idx) → ℝ) (y : Fin n → ℝ),
      Fin.append (Fin.append w u) y ∈ W idx → Fin.append w y ∈ Z) ∧
    ∀ (w : Fin p → ℝ) (T : ℝ), 1 ≤ T →
      ∃ 𝒮 : Finset (Σ idx : Fin J, Fin (q idx) → ℝ), (𝒮.card : ℝ) ≤ C * T ^ ε ∧
        Real.rationalPoints {y : Fin n → ℝ | Fin.append w y ∈ Z} T ⊆
          ⋃ s ∈ 𝒮, {y : Fin n → ℝ | Fin.append (Fin.append w s.2) y ∈ W s.1}

private lemma hasBlockFamilyCoverWith_mono_dim {D : OMinimalStructure} {p n m₁ m₂ : ℕ}
    {Z : Set (Fin (p + n) → ℝ)} {ε : ℝ} (h : HasBlockFamilyCoverWith D m₁ Z ε) (hm : m₁ ≤ m₂) :
    HasBlockFamilyCoverWith D m₂ Z ε :=
  let ⟨C, J, b, σ, q, W, hC, hb, hW, hsub, hcov⟩ := h
  ⟨C, J, b, σ, q, W, hC, fun i ↦ (hb i).trans hm, hW, hsub, hcov⟩

private lemma hasBlockFamilyCoverWith_of_finite_blocks {D : OMinimalStructure} {p n m K : ℕ}
    {Z : Set (Fin (p + n) → ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (b : Fin K → ℕ) (σ : ∀ k : Fin K, Fin (b k) ↪ Fin n) (W : Fin K → Set (Fin (p + n) → ℝ))
    (hb : ∀ k, b k ≤ m) (hW_def : ∀ k, D.IsDefinable (W k))
    (hW_blk : ∀ (k : Fin K) (w : Fin p → ℝ), ({y | Fin.append w y ∈ W k}).Nonempty →
      IsRegularBlockWith D (b k) (σ k) {y | Fin.append w y ∈ W k})
    (hW_sub : ∀ k, W k ⊆ Z) (hZ_cov : Z ⊆ ⋃ k : Fin K, W k) : HasBlockFamilyCoverWith D m Z ε := by
  let idx0 : Fin (p + n) → Fin ((p + 0) + n) :=
    Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd 0 i)) (Fin.natAdd (p + 0))
  have hcomp : ∀ (wu : Fin (p + 0) → ℝ) (y : Fin n → ℝ),
      Fin.append wu y ∘ idx0 = Fin.append (wu ∘ Fin.castAdd 0) y := fun _ _ ↦
    funext (Fin.addCases (fun _ ↦ by
        dsimp only [idx0, Function.comp_apply]; rw [Fin.addCases_left, Fin.append_left,
          Fin.append_left]; rfl) (fun _ ↦ by simp [idx0, Fin.append_right]))
  refine ⟨(K : ℝ) + 1, K, b, σ, fun _ ↦ 0, fun k ↦ {z | z ∘ idx0 ∈ W k}, by positivity, hb,
    fun k ↦ ⟨(hW_def k).preimage_coord idx0, fun wu hne ↦ by
      have heq : {y | Fin.append wu y ∈ ({z | z ∘ idx0 ∈ W k} : Set _)} =
          {y | Fin.append (wu ∘ Fin.castAdd 0) y ∈ W k} := by ext y; simp [hcomp]
      dsimp only at hne ⊢; rw [heq]; exact hW_blk k (wu ∘ Fin.castAdd 0) (heq ▸ hne)⟩,
    fun k w u y hy ↦ hW_sub k (by
      have h1 : Fin.append (Fin.append w u) y ∘ idx0 ∈ W k := hy
      rwa [hcomp, append_comp_castAdd] at h1), fun w T hT ↦ ?_⟩
  refine ⟨Finset.univ.image fun k : Fin K ↦ ⟨k, Fin.elim0⟩, ?_, fun y hy ↦ ?_⟩
  · have : ((Finset.univ.image fun k : Fin K ↦ (⟨k, Fin.elim0⟩ :
        Σ _ : Fin K, Fin 0 → ℝ)).card : ℝ) ≤ (K : ℝ) := by
      exact_mod_cast Finset.card_image_le.trans (by simp : (Finset.univ : Finset (Fin K)).card ≤ K)
    have : (1 : ℝ) ≤ T ^ ε := Real.one_le_rpow hT hε; nlinarith
  · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hZ_cov (Real.mem_rationalPoints_iff.mp hy).1)
    refine Set.mem_iUnion₂.mpr ⟨⟨k, Fin.elim0⟩, Finset.mem_image_of_mem _ (Finset.mem_univ k), ?_⟩
    change Fin.append (Fin.append w Fin.elim0) y ∘ idx0 ∈ W k; rwa [hcomp, append_comp_castAdd]

private lemma hasBlockFamilyCoverWith_of_sigmaParamCover {D : OMinimalStructure} {p n m J₀ : ℕ}
    {q₀ : Fin J₀ → ℕ} {Z : Set (Fin (p + n) → ℝ)}
    {E : ∀ idx : Fin J₀, Set (Fin ((p + q₀ idx) + n) → ℝ)} {ε₁ ε₂ : ℝ}
    (hEZ : ∀ idx w c y, Fin.append (Fin.append w c) y ∈ E idx → Fin.append w y ∈ Z)
    (hE : ∀ idx : Fin J₀, HasBlockFamilyCoverWith D m (E idx) ε₂) {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hparam : ∀ (w : Fin p → ℝ) (T : ℝ), 1 ≤ T →
      ∃ 𝒞 : Finset (Σ idx : Fin J₀, Fin (q₀ idx) → ℝ), (𝒞.card : ℝ) ≤ C₁ * T ^ ε₁ ∧
        Real.rationalPoints {y : Fin n → ℝ | Fin.append w y ∈ Z} T ⊆
          ⋃ c ∈ 𝒞, Real.rationalPoints {y | Fin.append (Fin.append w c.2) y ∈ E c.1} T) :
    HasBlockFamilyCoverWith D m Z (ε₁ + ε₂) := by
  choose C_E J_E b_E σ_E q_E W_E hC_E hb_E hW_E hsub_E hcov_E using hE
  let C_max : ℝ := 1 + ∑ idx : Fin J₀, C_E idx
  have hC_le : ∀ idx, C_E idx ≤ C_max := fun idx ↦ by
    have := Finset.single_le_sum (fun i _ ↦ (hC_E i).le) (Finset.mem_univ idx); linarith
  have hC_pos : 0 < C_max := by
    have : 0 ≤ ∑ i : Fin J₀, C_E i := Finset.sum_nonneg fun i _ ↦ (hC_E i).le; linarith
  let e : (Σ idx : Fin J₀, Fin (J_E idx)) ≃ Fin (∑ idx, J_E idx) := finSigmaFinEquiv
  let reassoc (a : Σ idx : Fin J₀, Fin (J_E idx)) :
      Fin (((p + q₀ a.1) + q_E a.1 a.2) + n) → Fin ((p + (q₀ a.1 + q_E a.1 a.2)) + n) :=
    Fin.addCases (Fin.addCases (Fin.addCases (fun i ↦ Fin.castAdd n (Fin.castAdd _ i))
      (fun c ↦ Fin.castAdd n (Fin.natAdd p (Fin.castAdd _ c))))
      (fun u ↦ Fin.castAdd n (Fin.natAdd p (Fin.natAdd _ u)))) (Fin.natAdd _)
  have hre : ∀ a w (c : Fin (q₀ a.1) → ℝ) (u : Fin (q_E a.1 a.2) → ℝ) (y : Fin n → ℝ),
      Fin.append (Fin.append w (Fin.append c u)) y ∘ reassoc a =
        Fin.append (Fin.append (Fin.append w c) u) y := fun _ _ _ _ _ ↦
    funext (Fin.addCases (Fin.addCases (Fin.addCases (fun _ ↦ by simp [reassoc, Fin.append_left])
      (fun _ ↦ by simp [reassoc, Fin.append_left, Fin.append_right]))
      (fun _ ↦ by simp [reassoc, Fin.append_left, Fin.append_right]))
      (fun _ ↦ by simp [reassoc, Fin.append_right]))
  let q (k : Fin (∑ idx, J_E idx)) := q₀ (e.symm k).1 + q_E (e.symm k).1 (e.symm k).2
  let W (k : Fin (∑ idx, J_E idx)) : Set (Fin ((p + q k) + n) → ℝ) :=
    {z | z ∘ reassoc (e.symm k) ∈ W_E (e.symm k).1 (e.symm k).2}
  refine ⟨C₁ * C_max, ∑ idx, J_E idx, fun k ↦ b_E (e.symm k).1 (e.symm k).2,
    fun k ↦ σ_E (e.symm k).1 (e.symm k).2, q, W, mul_pos hC₁ hC_pos, fun k ↦ hb_E _ _,
    fun k ↦ ⟨(hW_E _ _).1.preimage_coord _, fun wcu hne ↦ ?_⟩, fun k w cu y hy ↦ ?_,
    fun w T hT ↦ ?_⟩
  · let a := e.symm k; let w := wcu ∘ Fin.castAdd (q k); let cu := wcu ∘ Fin.natAdd p
    let c := cu ∘ Fin.castAdd (q_E a.1 a.2); let u := cu ∘ Fin.natAdd (q₀ a.1)
    have heq : {y | Fin.append wcu y ∈ W k} =
        {y | Fin.append (Fin.append (Fin.append w c) u) y ∈ W_E a.1 a.2} := by
      ext y; rw [← append_split wcu, ← append_split (wcu ∘ Fin.natAdd p)]
      simp only [W, Set.mem_ofPred_eq]; exact hre a w c u y ▸ Iff.rfl
    rw [heq]; exact (hW_E a.1 a.2).2 (Fin.append (Fin.append w c) u) (heq ▸ hne)
  · let a := e.symm k; let c := cu ∘ Fin.castAdd (q_E a.1 a.2); let u := cu ∘ Fin.natAdd (q₀ a.1)
    exact hEZ a.1 w c y (hsub_E a.1 a.2 (Fin.append w c) u y (by
      have h1 : Fin.append (Fin.append w (Fin.append c u)) y ∘ reassoc a ∈ W_E a.1 a.2 := by
        rwa [append_split cu]
      rwa [hre] at h1))
  · obtain ⟨𝒞, h𝒞_card, h𝒞_cov⟩ := hparam w T hT
    choose 𝒮 hS_card hS_cov using fun (c : Σ idx : Fin J₀, Fin (q₀ idx) → ℝ) ↦
      hcov_E c.1 (Fin.append w c.2) T hT
    let lift (c : Σ idx : Fin J₀, Fin (q₀ idx) → ℝ)
        (s : Σ j : Fin (J_E c.1), Fin (q_E c.1 j) → ℝ) :
        Σ k : Fin (∑ idx, J_E idx), Fin (q k) → ℝ :=
      ⟨e ⟨c.1, s.1⟩,
        fun i ↦ Fin.append c.2 s.2 (Fin.cast (by dsimp only [q]; rw [Equiv.symm_apply_apply]) i)⟩
    refine ⟨𝒞.biUnion fun c ↦ (𝒮 c).image (lift c), ?_, fun y hy ↦ ?_⟩
    · calc ((𝒞.biUnion fun c ↦ (𝒮 c).image (lift c)).card : ℝ)
          ≤ (𝒞.card : ℝ) * (C_max * T ^ ε₂) := card_biUnion_le_mul 𝒞 _ fun c _ ↦
            ((by exact_mod_cast Finset.card_image_le : (((𝒮 c).image (lift c)).card : ℝ) ≤
              ((𝒮 c).card : ℝ)).trans (hS_card c)).trans
              (mul_le_mul_of_nonneg_right (hC_le c.1) (Real.rpow_nonneg (by linarith) _))
        _ ≤ (C₁ * T ^ ε₁) * (C_max * T ^ ε₂) := by gcongr
        _ = (C₁ * C_max) * T ^ (ε₁ + ε₂) := by rw [Real.rpow_add (by linarith)]; ring
    · obtain ⟨c, hc𝒞, hyc⟩ := Set.mem_iUnion₂.mp (h𝒞_cov hy)
      obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp (hS_cov c hyc)
      refine Set.mem_iUnion₂.mpr ⟨lift c s, Finset.mem_biUnion.mpr
        ⟨c, hc𝒞, Finset.mem_image_of_mem _ hs⟩, ?_⟩
      have hgen : ∀ (a : Σ idx : Fin J₀, Fin (J_E idx)) (ha : a = ⟨c.1, s.1⟩)
          (cu : Fin (q₀ a.1 + q_E a.1 a.2) → ℝ),
          (∀ i, cu i = Fin.append c.2 s.2 (Fin.cast (by rw [ha]) i)) →
          Fin.append (Fin.append w cu) y ∘ reassoc a ∈ W_E a.1 a.2 := by
        rintro _ rfl cu hcu
        rw [show cu = Fin.append c.2 s.2 from funext fun i ↦ by simpa using hcu i, hre ⟨c.1, s.1⟩]
        exact hys
      exact hgen (e.symm (e ⟨c.1, s.1⟩)) (Equiv.symm_apply_apply e _) (lift c s).2 fun _ ↦ rfl

private lemma hasBlockFamilyCoverWith_biUnion {D : OMinimalStructure} {p n m : ℕ} {ι : Type*}
    (s : Finset ι) {F : ι → Set (Fin (p + n) → ℝ)} {ε : ℝ}
    (hF : ∀ i ∈ s, HasBlockFamilyCoverWith D m (F i) ε) :
    HasBlockFamilyCoverWith D m (⋃ i ∈ s, F i) ε := by
  let eFin := s.equivFin
  choose C_F J_F b_F σ_F q_F W_F hC_F hb_F hW_F hsub_F hcov_F using fun k : Fin s.card ↦
    hF (eFin.symm k).1 (eFin.symm k).2
  let e : (Σ k : Fin s.card, Fin (J_F k)) ≃ Fin (∑ k, J_F k) := finSigmaFinEquiv
  let q (k : Fin (∑ k, J_F k)) := q_F (e.symm k).1 (e.symm k).2
  refine ⟨1 + ∑ k, C_F k, ∑ k, J_F k, fun k ↦ b_F (e.symm k).1 (e.symm k).2,
    fun k ↦ σ_F (e.symm k).1 (e.symm k).2, q, fun k ↦ W_F (e.symm k).1 (e.symm k).2,
    by have : 0 ≤ ∑ k, C_F k := Finset.sum_nonneg fun k _ ↦ (hC_F k).le; linarith, fun k ↦ hb_F _ _,
    fun k ↦ hW_F _ _, fun k w u y hy ↦ Set.mem_iUnion₂.mpr
      ⟨(eFin.symm (e.symm k).1).1, (eFin.symm (e.symm k).1).2, hsub_F _ _ w u y hy⟩,
    fun w T hT ↦ ?_⟩
  choose 𝒮 hS_card hS_cov using fun k : Fin s.card ↦ hcov_F k w T hT
  let lift (k : Fin s.card) (t : Σ j : Fin (J_F k), Fin (q_F k j) → ℝ) :
      Σ idx : Fin (∑ k, J_F k), Fin (q idx) → ℝ :=
    ⟨e ⟨k, t.1⟩, fun i ↦ t.2 (Fin.cast (by dsimp only [q]; rw [Equiv.symm_apply_apply]) i)⟩
  refine ⟨(Finset.univ : Finset (Fin s.card)).biUnion fun k ↦ (𝒮 k).image (lift k), ?_,
    fun y hy ↦ ?_⟩
  · have hTp : 0 ≤ T ^ ε := Real.rpow_nonneg (by linarith) _
    calc (((Finset.univ : Finset (Fin s.card)).biUnion fun k ↦ (𝒮 k).image (lift k)).card : ℝ)
        ≤ ∑ k : Fin s.card, (((𝒮 k).image (lift k)).card : ℝ) := by
          exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ k, (C_F k * T ^ ε) := Finset.sum_le_sum fun k _ ↦
          (by exact_mod_cast Finset.card_image_le : (((𝒮 k).image (lift k)).card : ℝ) ≤
            ((𝒮 k).card : ℝ)).trans (hS_card k)
      _ = (∑ k, C_F k) * T ^ ε := (Finset.sum_mul ..).symm
      _ ≤ (1 + ∑ k, C_F k) * T ^ ε := by nlinarith
  · obtain ⟨hyU, hyrat⟩ := Real.mem_rationalPoints_iff.mp hy
    obtain ⟨i, hi, hyi⟩ := Set.mem_iUnion₂.mp hyU; let k := eFin ⟨i, hi⟩
    obtain ⟨t, ht, hyt⟩ := Set.mem_iUnion₂.mp
      (hS_cov k (Real.mem_rationalPoints_iff.mpr ⟨by simpa [k] using hyi, hyrat⟩))
    refine Set.mem_iUnion₂.mpr ⟨lift k t, Finset.mem_biUnion.mpr
      ⟨k, Finset.mem_univ k, Finset.mem_image_of_mem _ ht⟩, ?_⟩
    have hgen : ∀ (a : Σ k : Fin s.card, Fin (J_F k)) (ha : a = ⟨k, t.1⟩)
        (u : Fin (q_F a.1 a.2) → ℝ), (∀ i, u i = t.2 (Fin.cast (by rw [ha]) i)) →
          Fin.append (Fin.append w u) y ∈ W_F a.1 a.2 := by
      rintro _ rfl u hu; rw [show u = t.2 from funext fun i ↦ by simpa using hu i]; exact hyt
    exact hgen (e.symm (e ⟨k, t.1⟩)) (Equiv.symm_apply_apply e _) (lift k t).2 fun _ ↦ rfl

private lemma hasBlockFamilyCoverWith_union {D : OMinimalStructure} {p n m : ℕ}
    {Z₁ Z₂ Z : Set (Fin (p + n) → ℝ)} {ε : ℝ}
    (h1 : HasBlockFamilyCoverWith D m Z₁ ε) (h2 : HasBlockFamilyCoverWith D m Z₂ ε)
    (h1Z : Z₁ ⊆ Z) (h2Z : Z₂ ⊆ Z) (hZ : Z ⊆ Z₁ ∪ Z₂) : HasBlockFamilyCoverWith D m Z ε := by
  rw [show Z = ⋃ i ∈ (Finset.univ : Finset Bool), if i then Z₁ else Z₂ by
    ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left]
    exact ⟨fun hz ↦ (hZ hz).elim (fun h ↦ ⟨true, h⟩) (fun h ↦ ⟨false, h⟩),
      fun ⟨b, hb⟩ ↦ by cases b <;> [exact h2Z hb; exact h1Z hb]⟩]
  exact hasBlockFamilyCoverWith_biUnion Finset.univ fun b _ ↦ by cases b <;> [exact h2; exact h1]

private lemma hasBlockFamilyCoverWith_of_bounded {D : OMinimalStructure} {p n m : ℕ}
    {Z : Set (Fin (p + n) → ℝ)} (hZ_def : D.IsDefinable Z) (hZ_dim : HasFiberDimLe D m Z)
    {ε : ℝ}
    (hbdd : ∀ Z' : Set (Fin (p + n) → ℝ), D.IsDefinable Z' → HasFiberDimLe D m Z' →
      (∀ w y, Fin.append w y ∈ Z' → y ∈ posUnitCube n) → HasBlockFamilyCoverWith D m Z' ε) :
    HasBlockFamilyCoverWith D m Z ε := by
  rw [show Z = ⋃ s ∈ (Finset.univ : Finset (Fin n → Bool)),
      {z : Fin (p + n) → ℝ | z ∈ Z ∧ z ∘ Fin.natAdd p ∈ quadrant n s} by
    ext z; simp only [Set.mem_iUnion, Finset.mem_univ, exists_true_left, Set.mem_ofPred_eq]
    exact ⟨fun hz ↦ ⟨fun i ↦ decide (1 < |z (Fin.natAdd p i)|), hz, fun i ↦ by
      by_cases h : 1 < |z (Fin.natAdd p i)| <;> [simp [h]; (simp [h]; linarith)]⟩,
      fun ⟨_, hz, _⟩ ↦ hz⟩]
  refine hasBlockFamilyCoverWith_biUnion Finset.univ fun s _ ↦ ?_
  let Q := {z : Fin (p + n) → ℝ | z ∈ Z ∧ z ∘ Fin.natAdd p ∈ quadrant n s}
  have hQ_def := hZ_def.inter ((isDefinable_quadrant D n s).preimage_coord (Fin.natAdd p))
  have hfQ : D.IsDefinableMap Q (fun z ↦ boundMap s (z ∘ Fin.natAdd p)) :=
    ⟨hQ_def, fun i ↦ ((isDefinableMap_boundMap D n s).2 i).comp_map
      ⟨hQ_def, fun r ↦ IsDefinableFun.proj hQ_def (Fin.natAdd p r)⟩ fun _ h ↦ h.2⟩
  let Zs : Set (Fin (p + n) → ℝ) := {z | ∃ x,
    (Fin.append (z ∘ Fin.castAdd n) x ∈ Z ∧ x ∈ quadrant n s) ∧ boundMap s x = z ∘ Fin.natAdd p}
  have hZs_eq : Zs = {z | ∃ x, Fin.append (z ∘ Fin.castAdd n) x ∈ Q ∧
      boundMap s (Fin.append (z ∘ Fin.castAdd n) x ∘ Fin.natAdd p) = z ∘ Fin.natAdd p} := by
    ext z; simp [Zs, Q, append_comp_natAdd]
  obtain ⟨C, J, b, σ, q, W, hC, hb, hW, hsub, hcov⟩ := hbdd Zs
    (hZs_eq ▸ isDefinable_fiberImage hfQ)
    (hZs_eq ▸ (hZ_dim.mono (X := Q) fun _ h ↦ h.1).image_of_isDefinableMap hfQ)
    fun _ _ ⟨_, ⟨_, hxq⟩, hbx⟩ ↦ by
      rw [append_comp_natAdd] at hbx; exact hbx ▸ boundMap_mem_posUnitCube hxq
  let W_unb (idx : Fin J) : Set (Fin ((p + q idx) + n) → ℝ) :=
    {z | z ∘ Fin.natAdd (p + q idx) ∈ quadrant n s ∧
      Fin.append (z ∘ Fin.castAdd n) (boundMap s (z ∘ Fin.natAdd (p + q idx))) ∈ W idx}
  refine ⟨C * (8 : ℝ) ^ ε, J, b, σ, q, W_unb, by positivity, hb, fun idx ↦ ?_,
    fun idx w u x hx ↦ ?_, fun w T hT ↦ ?_⟩
  · have hdom := (isDefinable_quadrant D n s).preimage_coord (Fin.natAdd (p + q idx))
    have hf : D.IsDefinableMap {z | z ∘ Fin.natAdd (p + q idx) ∈ quadrant n s}
        (fun z ↦ Fin.append (z ∘ Fin.castAdd n) (boundMap s (z ∘ Fin.natAdd (p + q idx)))) :=
      ⟨hdom, Fin.addCases
        (fun a ↦ (IsDefinableFun.proj hdom (Fin.castAdd n a)).congr fun _ _ ↦ by
          simp [Fin.append_left])
        (fun i ↦ (((isDefinableMap_boundMap D n s).2 i).comp_map
          ⟨hdom, fun r ↦ IsDefinableFun.proj hdom (Fin.natAdd (p + q idx) r)⟩
          fun _ h ↦ h).congr fun _ _ ↦ by simp only [Fin.append_right]; rfl)⟩
    refine ⟨IsDefinable.preimage_map hf (hW idx).1, fun wu ⟨x₀, hx₀⟩ ↦ ?_⟩
    have hB := (hW idx).2 wu ⟨boundMap s x₀, by
      simpa [W_unb, append_comp_castAdd, append_comp_natAdd] using hx₀.2⟩
    have hB_ne : ∀ y ∈ {y | Fin.append wu y ∈ W idx}, ∀ i, s i = true → 4 * y i - 2 ≠ 0 := by
      intro y hy i hsi
      obtain ⟨x, ⟨_, hxq⟩, hbx⟩ := hsub idx (wu ∘ Fin.castAdd (q idx)) (wu ∘ Fin.natAdd p) y
        (by rwa [append_split wu])
      rw [append_comp_natAdd] at hbx; rw [← hbx]
      have hxi := hxq i; simp only [hsi, Bool.true_eq_false, ↓reduceIte] at hxi
      simp only [boundMap, hsi, Bool.true_eq_false, ↓reduceIte]
      rw [show 4 * (((x i)⁻¹ + 2) / 4) - 2 = (x i)⁻¹ by ring]
      exact inv_ne_zero fun h0 ↦ by simp [h0] at hxi; linarith
    rw [show {x | Fin.append wu x ∈ W_unb idx} = unboundMap s '' {y | Fin.append wu y ∈ W idx} by
      ext x; simp only [W_unb, Set.mem_ofPred_eq, append_comp_castAdd, append_comp_natAdd,
        Set.mem_image]
      refine ⟨fun ⟨_, hxW⟩ ↦ ⟨boundMap s x, hxW, unboundMap_boundMap s x⟩, fun ⟨y, hyW, hyx⟩ ↦ ?_⟩
      obtain ⟨x', ⟨_, hx'q⟩, hbx'⟩ := hsub idx (wu ∘ Fin.castAdd (q idx)) (wu ∘ Fin.natAdd p) y
        (by rwa [append_split wu])
      rw [append_comp_natAdd] at hbx'
      have hx'eq : x = x' := by rw [← hyx, ← hbx', unboundMap_boundMap]
      exact ⟨hx'eq ▸ hx'q, by rwa [hx'eq, hbx']⟩]
    exact isRegularBlockWith_unboundMap hB hB_ne
  · simp only [W_unb, Set.mem_ofPred_eq, append_comp_castAdd, append_comp_natAdd] at hx ⊢
    obtain ⟨x', ⟨hx'Z, _⟩, hbx'⟩ := hsub idx w u (boundMap s x) hx.2
    rw [append_comp_castAdd] at hx'Z; rw [append_comp_natAdd] at hbx'
    exact ⟨(by simpa only [unboundMap_boundMap] using congrArg (unboundMap s) hbx'.symm :
      x = x') ▸ hx'Z, hx.1⟩
  · obtain ⟨𝒮, hS_card, hS_cov⟩ := hcov w (8 * T) (by linarith)
    refine ⟨𝒮, hS_card.trans_eq (by rw [Real.mul_rpow (by norm_num) (by linarith)]; ring),
      fun x hx ↦ ?_⟩
    obtain ⟨⟨hxZ, hxq⟩, hxrat⟩ := Real.mem_rationalPoints_iff.mp hx; rw [append_comp_natAdd] at hxq
    obtain ⟨s₀, hs₀, hyW⟩ := Set.mem_iUnion₂.mp (hS_cov (Real.mem_rationalPoints_iff.mpr
      ⟨⟨x, ⟨by rwa [append_comp_castAdd], hxq⟩, by rw [append_comp_natAdd]⟩,
        (Real.mem_rationalPoints_iff.mp (boundMap_mem_rationalPoints
          (Real.mem_rationalPoints_iff.mpr ⟨Set.mem_univ _, hxrat⟩))).2⟩))
    exact Set.mem_iUnion₂.mpr ⟨s₀, hs₀, by
      simpa [W_unb, append_comp_castAdd, append_comp_natAdd] using ⟨hxq, hyW⟩⟩

private lemma hasBlockFamilyCoverWith_zero {D : OMinimalStructure} {p n : ℕ}
    {Z : Set (Fin (p + n) → ℝ)} (hZ_def : D.IsDefinable Z) (hZ_dim : HasFiberDimLe D 0 Z)
    {ε : ℝ} (hε : 0 < ε) : HasBlockFamilyCoverWith D 0 Z ε := by
  classical
  obtain ⟨𝒟, h𝒟_part, h𝒟_compat⟩ := exists_cellPartition_smooth_nat (D := D) 0 {Z}
    (fun S hS ↦ by simpa [Finset.mem_singleton.mp hS] using hZ_def)
  let eZ := (𝒟.filter fun C ↦ C ⊆ Z).equivFin
  refine hasBlockFamilyCoverWith_of_finite_blocks hε.le (fun _ : Fin _ ↦ 0)
    (fun _ ↦ Function.Embedding.ofIsEmpty) (fun k ↦ (eZ.symm k).1) (fun _ ↦ le_rfl)
    (fun k ↦ let ⟨_, hC⟩ := h𝒟_part.1 _ (Finset.mem_filter.mp (eZ.symm k).2).1; hC.isDefinable)
    (fun k w ⟨y₀, hy₀⟩ ↦ ?_) (fun k ↦ (Finset.mem_filter.mp (eZ.symm k).2).2) fun z hz ↦ by
      obtain ⟨C, hC𝒟, hCZ, hzC⟩ :=
        exists_cell_subset_of_compat h𝒟_part h𝒟_compat (Finset.mem_singleton_self Z) hz
      exact Set.mem_iUnion.mpr ⟨eZ ⟨C, Finset.mem_filter.mpr ⟨hC𝒟, hCZ⟩⟩, by simpa using hzC⟩
  obtain ⟨τ, hC_cell⟩ := h𝒟_part.1 _ (Finset.mem_filter.mp (eZ.symm k).2).1
  have hCw := hC_cell.fiber_left w ⟨y₀, hy₀⟩
  have hdim0 := Nat.eq_zero_of_le_zero
    (hasFiberDimLe_iff.mp hZ_dim w _ _ hCw fun y hy ↦ (Finset.mem_filter.mp (eZ.symm k).2).2 hy)
  rw [show {y | Fin.append w y ∈ (eZ.symm k).1} = {y₀} by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hy ↦ hCw.injOn_openProj hy hy₀ (funext fun i ↦ Fin.elim0 (Fin.cast hdim0 i)),
      fun h ↦ h ▸ hy₀⟩]
  obtain ⟨hd, hc, _, U, ψ, hU⟩ := isRegularBlock_iff.mp (isRegularBlock_singleton D y₀)
  exact ⟨hd, hc, U, ψ, by simpa [Subsingleton.elim _ Function.Embedding.ofIsEmpty] using hU⟩

private lemma hasBlockFamilyCoverWith_diag {D : OMinimalStructure} {p n : ℕ}
    {Z : Set (Fin (p + n) → ℝ)} (hZ_def : D.IsDefinable Z) {ε : ℝ} (hε : 0 < ε)
    (hIH : ∀ Z' : Set (Fin (p + n) → ℝ), D.IsDefinable Z' → HasFiberDimLe D (n - 1) Z' →
      HasBlockFamilyCoverWith D (n - 1) Z' ε) : HasBlockFamilyCoverWith D n Z ε := by
  classical
  obtain ⟨𝒟, h𝒟_part, h𝒟_compat⟩ := exists_cellPartition_smooth_nat (D := D) 1 {Z}
    (fun S hS ↦ by simpa [Finset.mem_singleton.mp hS] using hZ_def)
  let 𝒟_eq := (𝒟.filter fun C ↦ C ⊆ Z).filter fun C ↦ ∃ τ : CellType (p + n),
    D.IsSmoothCell 1 τ C ∧ (CellType.rightSuffix (p := p) (n := n) τ).dim = n
  let 𝒟_lt := (𝒟.filter fun C ↦ C ⊆ Z).filter fun C ↦ ∃ τ : CellType (p + n),
    D.IsSmoothCell 1 τ C ∧ (CellType.rightSuffix (p := p) (n := n) τ).dim < n
  have hcov_eq : HasBlockFamilyCoverWith D n (⋃ C ∈ 𝒟_eq, C) ε := by
    let eEq := 𝒟_eq.equivFin
    refine hasBlockFamilyCoverWith_of_finite_blocks hε.le (fun _ : Fin 𝒟_eq.card ↦ n)
      (fun _ ↦ Function.Embedding.refl _) (fun k ↦ (eEq.symm k).1) (fun _ ↦ le_rfl)
      (fun k ↦ let ⟨_, _, hc, _⟩ := Finset.mem_filter.mp (eEq.symm k).2; hc.isDefinable)
      (fun k w hne ↦ ?_) (fun k ↦ Set.subset_biUnion_of_mem (u := id) (eEq.symm k).2) fun z hz ↦ by
        obtain ⟨C, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
        exact Set.mem_iUnion.mpr ⟨eEq ⟨C, hC⟩, by simpa using hzC⟩
    obtain ⟨_, _, hC_cell, hdim⟩ := Finset.mem_filter.mp (eEq.symm k).2
    have hCw := (hC_cell.of_le (Nat.zero_le 1)).fiber_left w hne
    exact ⟨hCw.isDefinable, hCw.isConnected, _, id, hCw.isOpen_of_dim_eq hdim, hCw.isConnected,
      hCw.isDefinable, fun _ _ ↦ rfl, fun _ _ i ↦ TauCeti.isNashAt_apply i, (Set.image_id _).symm⟩
  refine hasBlockFamilyCoverWith_union hcov_eq (hasBlockFamilyCoverWith_mono_dim (hIH _
      (IsDefinable.biUnion_finset 𝒟_lt fun C hC ↦
        let ⟨_, _, hc, _⟩ := Finset.mem_filter.mp hC; hc.isDefinable)
      (hasFiberDimLe_biUnion_cells_lt 𝒟_lt fun C hC ↦ (Finset.mem_filter.mp hC).2))
        (Nat.sub_le n 1))
    (fun _ hz ↦ let ⟨_, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
      (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2 hzC)
    (fun _ hz ↦ let ⟨_, hC, hzC⟩ := Set.mem_iUnion₂.mp hz
      (Finset.mem_filter.mp (Finset.mem_filter.mp hC).1).2 hzC) fun z hz ↦ ?_
  obtain ⟨C, hC𝒟, hCZ, hzC⟩ :=
    exists_cell_subset_of_compat h𝒟_part h𝒟_compat (Finset.mem_singleton_self Z) hz
  obtain ⟨τ, hC_cell⟩ := h𝒟_part.1 C hC𝒟
  have hle := (CellType.rightSuffix (p := p) (n := n) τ).dim_le
  by_cases heq : (CellType.rightSuffix (p := p) (n := n) τ).dim = n
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC𝒟, hCZ⟩,
      τ, hC_cell, heq⟩, hzC⟩)
  · exact Or.inr (Set.mem_iUnion₂.mpr ⟨C, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hC𝒟, hCZ⟩,
      τ, hC_cell, by omega⟩, hzC⟩)

private lemma hasBlockFamilyCoverWith_step {D : OMinimalStructure}
    (hreparam : ∀ (r m p n : ℕ) (X : Set (Fin (p + n) → ℝ)), D.IsDefinable X → HasFiberDimLe D m X →
      (∀ w y, Fin.append w y ∈ X → y ∈ posUnitCube n) → HasUniformReparameterization D r m X)
    {m n' p : ℕ} (hm : 1 ≤ m) (hmn : m < n' + 1)
    {Z : Set (Fin (p + (n' + 1)) → ℝ)} (hZ_def : D.IsDefinable Z) (hZ_dim : HasFiberDimLe D m Z)
    {ε : ℝ} (hε : 0 < ε)
    (hIH_m : ∀ (p₁ : ℕ) (Z₁ : Set (Fin (p₁ + (n' + 1)) → ℝ)) {ε₁ : ℝ}, 0 < ε₁ →
      D.IsDefinable Z₁ → HasFiberDimLe D (m - 1) Z₁ → HasBlockFamilyCoverWith D (m - 1) Z₁ ε₁)
    (hIH_n : ∀ (p₁ : ℕ) (Z₁ : Set (Fin (p₁ + n') → ℝ)) {ε₁ : ℝ}, 0 < ε₁ →
      D.IsDefinable Z₁ → HasFiberDimLe D m Z₁ → HasBlockFamilyCoverWith D m Z₁ ε₁) :
    HasBlockFamilyCoverWith D m Z ε := by
  refine hasBlockFamilyCoverWith_of_bounded hZ_def hZ_dim fun Zs hZs_def hZs_dim hZs_cube ↦ ?_
  let ε₃ : ℝ := ε / 3; have hε₃ : 0 < ε₃ := by positivity
  obtain ⟨d, r, C₁, _, _, hC₁, hBP⟩ := Real.exists_hypersurface_cover_rationalPoints hmn hε₃
  obtain ⟨K, Pdom, Φ, _, _, hΦ_bd, hΦ_cov⟩ :=
    hasUniformReparameterization_iff.mp (hreparam r m p (n' + 1) Zs hZs_def hZs_dim hZs_cube)
  let M := (monomialSet (n' + 1) d).card
  let Aset : Finset ((Fin (n' + 1) → ℕ) × Fin (n' + 1)) := monomialSet (n' + 1) d ×ˢ Finset.univ
  let eA := Aset.equivFin
  let E_a (k : Fin Aset.card) : Set (Fin ((p + M) + (n' + 1)) → ℝ) :=
    let a := (eA.symm k).1
    {z | Fin.append ((z ∘ Fin.castAdd (n' + 1)) ∘ Fin.castAdd M) (z ∘ Fin.natAdd (p + M)) ∈ Zs ∧
      let Q := iterPderiv a.1 (polyOfCoeff (n' + 1) d ((z ∘ Fin.castAdd (n' + 1)) ∘ Fin.natAdd p))
      MvPolynomial.eval (z ∘ Fin.natAdd (p + M)) Q = 0 ∧
        MvPolynomial.eval (z ∘ Fin.natAdd (p + M)) (MvPolynomial.pderiv a.2 Q) ≠ 0}
  have hEa_def : ∀ k, D.IsDefinable (E_a k) := fun k ↦ by
    let a := (eA.symm k).1
    let idx1 : Fin (p + (n' + 1)) → Fin ((p + M) + (n' + 1)) :=
      Fin.addCases (fun i ↦ Fin.castAdd (n' + 1) (Fin.castAdd M i)) (Fin.natAdd (p + M))
    let idx2 : Fin (M + (n' + 1)) → Fin ((p + M) + (n' + 1)) :=
      Fin.addCases (fun i ↦ Fin.castAdd (n' + 1) (Fin.natAdd p i)) (Fin.natAdd (p + M))
    refine ((hZs_def.preimage_coord idx1).inter
      ((isDefinable_etaleLocus D (n' + 1) d a.1 a.2).preimage_coord idx2)).of_eq (Set.ext fun z ↦
        ?_)
    have h1 : z ∘ idx1 = Fin.append ((z ∘ Fin.castAdd (n' + 1)) ∘ Fin.castAdd M)
        (z ∘ Fin.natAdd (p + M)) := funext (Fin.addCases (fun _ ↦ by simp [idx1, Fin.append_left])
          (fun _ ↦ by simp [idx1, Fin.append_right]))
    simp only [E_a, Set.mem_inter_iff, Set.mem_ofPred_eq, h1,
      show (z ∘ idx2) ∘ Fin.castAdd (n' + 1) = (z ∘ Fin.castAdd (n' + 1)) ∘ Fin.natAdd p from
        funext fun _ ↦ by simp [idx2],
      show (z ∘ idx2) ∘ Fin.natAdd (monomialSet (n' + 1) d).card = z ∘ Fin.natAdd (p + M) from
        funext fun _ ↦ by simp [idx2, M]]; rfl
  have hEa_dim : ∀ k, HasFiberDimLe D m (E_a k) := fun k ↦ hasFiberDimLe_iff.mpr fun wc τ C hC hCE ↦
    hasFiberDimLe_iff.mp hZs_dim (wc ∘ Fin.castAdd M) τ C hC fun y hy ↦ by
      have h1 := (hCE hy).1; rwa [append_comp_castAdd, append_comp_natAdd] at h1
  have hEa_cov : ∀ k : Fin Aset.card, HasBlockFamilyCoverWith D m (E_a k) (ε₃ + ε₃) := fun k ↦ by
    let a := (eA.symm k).1
    let projMap : (Fin ((p + M) + (n' + 1)) → ℝ) → (Fin n' → ℝ) :=
      fun z r ↦ z (Fin.natAdd (p + M) (a.2.succAbove r))
    have hproj_def : D.IsDefinableMap (E_a k) projMap :=
      ⟨hEa_def k, fun r ↦ IsDefinableFun.proj (hEa_def k) (Fin.natAdd (p + M) (a.2.succAbove r))⟩
    obtain ⟨C₂, J', b', σ', q', W', hC₂, hb', hW', _, hcov'⟩ := hIH_n (p + M) _ hε₃
      (isDefinable_fiberImage hproj_def) ((hEa_dim k).image_of_isDefinableMap hproj_def)
    let L (idx' : Fin J') : Set (Fin (((p + M) + q' idx') + (n' + 1)) → ℝ) :=
      {z | Fin.append ((z ∘ Fin.castAdd (n' + 1)) ∘ Fin.castAdd (q' idx'))
            (z ∘ Fin.natAdd ((p + M) + q' idx')) ∈ E_a k ∧
          Fin.append (z ∘ Fin.castAdd (n' + 1))
            ((z ∘ Fin.natAdd ((p + M) + q' idx')) ∘ a.2.succAbove) ∈ W' idx'}
    have hL_cov : ∀ idx' : Fin J', HasBlockFamilyCoverWith D m (L idx') ε₃ := fun idx' ↦ by
      let idxE : Fin ((p + M) + (n' + 1)) → Fin (((p + M) + q' idx') + (n' + 1)) :=
        Fin.addCases (fun i ↦ Fin.castAdd (n' + 1) (Fin.castAdd (q' idx') i)) (Fin.natAdd _)
      let idxW : Fin (((p + M) + q' idx') + n') → Fin (((p + M) + q' idx') + (n' + 1)) :=
        Fin.addCases (Fin.castAdd (n' + 1)) (fun r ↦ Fin.natAdd _ (a.2.succAbove r))
      have hL_def : D.IsDefinable (L idx') :=
        (((hEa_def k).preimage_coord idxE).inter ((hW' idx').1.preimage_coord idxW)).of_eq
          (Set.ext fun z ↦ by
            simp only [L, Set.mem_inter_iff, Set.mem_ofPred_eq,
              show z ∘ idxE = Fin.append ((z ∘ Fin.castAdd (n' + 1)) ∘ Fin.castAdd (q' idx'))
                (z ∘ Fin.natAdd ((p + M) + q' idx')) from funext (Fin.addCases
                  (fun _ ↦ by simp [idxE, Fin.append_left])
                  (fun _ ↦ by simp [idxE, Fin.append_right])),
              show z ∘ idxW = Fin.append (z ∘ Fin.castAdd (n' + 1))
                ((z ∘ Fin.natAdd ((p + M) + q' idx')) ∘ a.2.succAbove) from funext (Fin.addCases
                  (fun _ ↦ by simp [idxW, Fin.append_left])
                  (fun _ ↦ by simp [idxW, Fin.append_right]))])
      obtain ⟨K_l, W_l, R, hW_l, hR_def, hR_sub, hR_dim, hL_eq⟩ :=
        lift_etale_family (hW' idx') a.2
          (fun wcu ↦ iterPderiv a.1 (polyOfCoeff (n' + 1) d
            ((wcu ∘ Fin.castAdd (q' idx')) ∘ Fin.natAdd p))) hL_def
          fun wcu x ⟨hxE, hxW⟩ ↦ by
            rw [append_comp_castAdd, append_comp_natAdd] at hxE hxW
            have h2 := hxE.2; rw [append_comp_castAdd, append_comp_natAdd] at h2; exact ⟨hxW, h2⟩
      exact hasBlockFamilyCoverWith_union
        (hasBlockFamilyCoverWith_of_finite_blocks hε₃.le (fun _ ↦ b' idx')
          (fun _ ↦ (σ' idx').trans ⟨a.2.succAbove, a.2.succAbove_right_injective⟩) W_l
          (fun _ ↦ hb' idx') (fun i ↦ (hW_l i).2.1) (fun i ↦ (hW_l i).2.2)
          (fun i ↦ Set.subset_iUnion W_l i) subset_rfl)
        (hasBlockFamilyCoverWith_mono_dim (hIH_m _ R hε₃ hR_def (hasFiberDimLe_iff.mpr
          fun wcu τ C hC hCR ↦ by have := hR_dim wcu τ C hC hCR; have := hb' idx'; omega))
          (Nat.sub_le m 1))
        (fun _ hz ↦ let ⟨i, hzi⟩ := Set.mem_iUnion.mp hz; (hW_l i).1 hzi) hR_sub hL_eq.subset
    refine hasBlockFamilyCoverWith_of_sigmaParamCover (E := L)
      (fun _ _ _ _ hx ↦ by
        have h1 := hx.1; rwa [append_comp_castAdd, append_comp_castAdd, append_comp_natAdd] at h1)
      hL_cov hC₂ fun wc T hT ↦ ?_
    obtain ⟨𝒮', hS'_card, hS'_cov⟩ := hcov' wc T hT
    refine ⟨𝒮', hS'_card, fun x hx ↦ ?_⟩
    obtain ⟨hxE, hxrat⟩ := Real.mem_rationalPoints_iff.mp hx
    obtain ⟨s₀, hs₀, hys⟩ := Set.mem_iUnion₂.mp (hS'_cov (Real.mem_rationalPoints_iff.mpr
      ⟨⟨x, by rwa [append_comp_castAdd], funext fun r ↦ by simp [projMap, Fin.append_right]⟩,
        fun r ↦ hxrat (a.2.succAbove r)⟩))
    exact Set.mem_iUnion₂.mpr ⟨s₀, hs₀, Real.mem_rationalPoints_iff.mpr ⟨by
      simpa [L, append_comp_castAdd, append_comp_natAdd] using ⟨hxE, hys⟩, hxrat⟩⟩
  rw [show ε = ε₃ + (ε₃ + ε₃) by dsimp only [ε₃]; ring]
  refine hasBlockFamilyCoverWith_of_sigmaParamCover (E := E_a)
    (fun _ _ _ _ hx ↦ by
      have h1 := hx.1; rwa [append_comp_castAdd, append_comp_castAdd, append_comp_natAdd] at h1)
    hEa_cov (C₁ := (Aset.card : ℝ) * ((K : ℝ) * C₁ + 1) + 1) (by positivity) fun w T hT ↦ ?_
  classical
  let active := Finset.univ.filter fun j : Fin K ↦ w ∈ Pdom j
  choose Pset hP_card hP_deg hP_cov using fun j : {j : Fin K // j ∈ active} ↦
    hBP (fun t ↦ Φ j.1 (Fin.append w t)) (hΦ_bd j.1 w (Finset.mem_filter.mp j.2).2).1
      (fun t ht ↦ hZs_cube w _ ((hΦ_bd j.1 w (Finset.mem_filter.mp j.2).2).2 ht)) T hT
  let Pset_all := active.attach.biUnion Pset
  let coeffOf (P : MvPolynomial (Fin (n' + 1)) ℝ) : Fin M → ℝ :=
    if h : P.totalDegree ≤ d then (exists_polyOfCoeff_eq h).choose else 0
  let 𝒞 : Finset (Σ _ : Fin Aset.card, Fin M → ℝ) :=
    (Finset.univ : Finset (Fin Aset.card)).biUnion fun k ↦ Pset_all.image fun P ↦ ⟨k, coeffOf P⟩
  refine ⟨𝒞, ?_, fun x hx ↦ ?_⟩
  · have hP_all_le : (Pset_all.card : ℝ) ≤ (K : ℝ) * C₁ * T ^ ε₃ := by
      have hact : (active.attach.card : ℝ) ≤ (K : ℝ) := by
        rw [Finset.card_attach]
        exact_mod_cast (Finset.card_filter_le _ _).trans
          (by simp : (Finset.univ : Finset (Fin K)).card ≤ K)
      exact (card_biUnion_le_mul active.attach Pset fun j _ ↦ hP_card j).trans <|
        (mul_le_mul_of_nonneg_right hact (by positivity)).trans_eq (by ring)
    have h𝒞_le : (𝒞.card : ℝ) ≤ (Aset.card : ℝ) * (Pset_all.card : ℝ) := by
      simpa only [Finset.card_univ, Fintype.card_fin] using
        card_biUnion_le_mul (Finset.univ : Finset (Fin Aset.card))
          (fun k ↦ Pset_all.image fun P ↦ (⟨k, coeffOf P⟩ : Σ _ : Fin Aset.card, Fin M → ℝ))
          fun _ _ ↦ by exact_mod_cast Finset.card_image_le
    have : (1 : ℝ) ≤ T ^ ε₃ := Real.one_le_rpow hT hε₃.le
    have : (Aset.card : ℝ) * (Pset_all.card : ℝ) ≤
        (Aset.card : ℝ) * ((K : ℝ) * C₁ * T ^ ε₃) := by gcongr
    have : (0 : ℝ) ≤ (Aset.card : ℝ) := Nat.cast_nonneg _; nlinarith
  · obtain ⟨hxZ, hxrat⟩ := Real.mem_rationalPoints_iff.mp hx
    obtain ⟨j, hj_mem, t, ht_cube, rfl⟩ := Set.mem_iUnion₂.mp (hΦ_cov w hxZ)
    have hj_act : j ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_mem⟩
    obtain ⟨P, hP_in, hP_ev⟩ := Set.mem_iUnion₂.mp (hP_cov ⟨j, hj_act⟩
      (Real.mem_rationalPoints_iff.mpr ⟨Set.mem_image_of_mem _ ht_cube, hxrat⟩))
    obtain ⟨hP_ne, hP_deg⟩ := hP_deg ⟨j, hj_act⟩ P hP_in
    obtain ⟨α, j₀, hα_lt, _, _, hQ_ev, hQ_pd⟩ := exists_etale_poly_cover hP_ne hP_deg hP_ev
    let k := eA ⟨(α, j₀), Finset.mem_product.mpr ⟨mem_monomialSet_iff.mpr hα_lt.le,
      Finset.mem_univ j₀⟩⟩
    refine Set.mem_iUnion₂.mpr ⟨⟨k, coeffOf P⟩, Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨⟨j, hj_act⟩, Finset.mem_attach _ _,
        hP_in⟩)⟩, Real.mem_rationalPoints_iff.mpr ⟨?_, hxrat⟩⟩
    have hce : polyOfCoeff (n' + 1) d (coeffOf P) = P := by
      simp only [coeffOf, hP_deg, ↓reduceDIte]; exact (exists_polyOfCoeff_eq hP_deg).choose_spec
    simpa [E_a, append_comp_castAdd, append_comp_natAdd, k, Equiv.symm_apply_apply, hce] using
      ⟨hxZ, hQ_ev, hQ_pd⟩

private lemma exists_blockFamily_cover_rationalPoints_aux (D : OMinimalStructure)
    (hreparam : ∀ (r m p n : ℕ) (X : Set (Fin (p + n) → ℝ)), D.IsDefinable X → HasFiberDimLe D m X →
      (∀ w y, Fin.append w y ∈ X → y ∈ posUnitCube n) → HasUniformReparameterization D r m X) :
    ∀ (m n p : ℕ) (Z : Set (Fin (p + n) → ℝ)) {ε : ℝ}, 0 < ε →
      D.IsDefinable Z → HasFiberDimLe D m Z → HasBlockFamilyCoverWith D m Z ε := by
  intro m; induction m with
  | zero => intro _ _ _ _ hε hZ hdim; exact hasBlockFamilyCoverWith_zero hZ hdim hε
  | succ m ihm =>
    intro n; induction n with
    | zero => intro _ Z _ hε hZ _
              exact hasBlockFamilyCoverWith_mono_dim
                (hasBlockFamilyCoverWith_zero hZ (hasFiberDimLe_ambient D Z) hε) (Nat.zero_le _)
    | succ n' ihn =>
      intro p Z ε hε hZ hdim
      by_cases hlt : m + 1 < n' + 1
      · exact hasBlockFamilyCoverWith_step hreparam (Nat.succ_pos m) hlt hZ hdim hε
          (fun p₁ Z₁ {_} hε₁ h1 h2 ↦ ihm (n' + 1) p₁ Z₁ hε₁ h1 h2)
          (fun p₁ Z₁ {_} hε₁ h1 h2 ↦ ihn p₁ Z₁ hε₁ h1 h2)
      · by_cases heq : m + 1 = n' + 1
        · obtain rfl : m = n' := Nat.succ.inj heq
          exact hasBlockFamilyCoverWith_diag hZ hε (fun Z' h1 h2 ↦ ihm (m + 1) p Z' hε h1 h2)
        · exact hasBlockFamilyCoverWith_mono_dim
            (ihm (n' + 1) p Z hε hZ ((hasFiberDimLe_ambient D Z).mono_dim (by omega)))
              (Nat.le_succ m)

/-- **Pila–Wilkie (2006) Regular Nash Block Family Theorem.**
If an o-minimal structure `D` on `ℝ` admits uniform definable $C^r$ reparameterizations for all
bounded definable families, then for every `D`-definable family $Z \subseteq \mathbb{R}^{p + n}$
of fiber dimension at most $m$ and every $\varepsilon > 0$, there exist a constant $C > 0$ and
finitely many definable block families $W_0, \dots, W_{J-1}$ of dimensions $b_j \le m$ whose fibers
lie inside $Z_w$ such that for every $w \in \mathbb{R}^p$ and every $T \ge 1$, the rational points
$Z_w(\mathbb{Q}, T)$ of multiplicative height at most $T$ are covered by at most $C T^\varepsilon$
blocks from the families $W_j$. -/
theorem exists_blockFamily_cover_rationalPoints_of_reparam (D : OMinimalStructure)
    (hreparam : ∀ (r m p n : ℕ) (X : Set (Fin (p + n) → ℝ)), D.IsDefinable X → HasFiberDimLe D m X →
      (∀ w y, Fin.append w y ∈ X → y ∈ posUnitCube n) → HasUniformReparameterization D r m X)
    {p n m : ℕ} {Z : Set (Fin (p + n) → ℝ)} (hZ : D.IsDefinable Z) (hdim : HasFiberDimLe D m Z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (C : ℝ) (J : ℕ) (b : Fin J → ℕ) (q : Fin J → ℕ)
      (W : ∀ idx : Fin J, Set (Fin ((p + q idx) + n) → ℝ)),
      0 < C ∧ (∀ idx : Fin J, b idx ≤ m) ∧
      (∀ idx : Fin J, IsDefinableBlockFamily D (b idx) (W idx)) ∧
      (∀ (idx : Fin J) (w : Fin p → ℝ) (u : Fin (q idx) → ℝ) (y : Fin n → ℝ),
        Fin.append (Fin.append w u) y ∈ W idx → Fin.append w y ∈ Z) ∧
      ∀ (w : Fin p → ℝ) (T : ℝ), 1 ≤ T →
        ∃ 𝒮 : Finset (Σ idx : Fin J, Fin (q idx) → ℝ), (𝒮.card : ℝ) ≤ C * T ^ ε ∧
          Real.rationalPoints {y : Fin n → ℝ | Fin.append w y ∈ Z} T ⊆
            ⋃ s ∈ 𝒮, {y : Fin n → ℝ | Fin.append (Fin.append w s.2) y ∈ W s.1} := by
  obtain ⟨C, J, b, σ, q, W, hC, hb, hW, hsub, hcov⟩ :=
    exists_blockFamily_cover_rationalPoints_aux D hreparam m n p Z hε hZ hdim
  exact ⟨C, J, b, q, W, hC, hb, fun idx ↦ isDefinableBlockFamily_iff.mpr ⟨(hW idx).1,
    fun w u hne ↦ let ⟨hd, hc, U, ψ, hU⟩ := (hW idx).2 (Fin.append w u) hne
      isRegularBlock_iff.mpr ⟨hd, hc, σ idx, U, ψ, hU⟩⟩, hsub, hcov⟩

/-- **Regular Nash Block Covering Theorem for a Single Definable Set.**
Specialization of `exists_blockFamily_cover_rationalPoints_of_reparam` to `p = 0`, yielding the
exact block-covering hypothesis consumed by `pila_boundedDegree_of_blockCover`. -/
theorem exists_block_cover_rationalPoints_of_reparam (D : OMinimalStructure)
    (hreparam : ∀ (r m p n : ℕ) (X : Set (Fin (p + n) → ℝ)), D.IsDefinable X → HasFiberDimLe D m X →
      (∀ w y, Fin.append w y ∈ X → y ∈ posUnitCube n) → HasUniformReparameterization D r m X)
    (M : ℕ) (Z : Set (Fin M → ℝ)) (hZ : D.IsDefinable Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T →
      ∃ ℬ : Finset (Set (Fin M → ℝ)), (ℬ.card : ℝ) ≤ C * T ^ ε ∧
        (∀ B ∈ ℬ, B ⊆ Z ∧ ∃ b : ℕ, IsRegularBlock D b B) ∧
          Real.rationalPoints Z T ⊆ ⋃ B ∈ ℬ, B := by
  let Z0 : Set (Fin (0 + M) → ℝ) := {z | z ∘ Fin.natAdd 0 ∈ Z}
  obtain ⟨C, J, b, q, W, hC, _, hW, hsub, hcov⟩ :=
    exists_blockFamily_cover_rationalPoints_of_reparam D hreparam (hZ.preimage_coord (Fin.natAdd 0))
      (hasFiberDimLe_ambient D Z0) hε
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  classical
  obtain ⟨𝒮, hS_card, hS_cov⟩ := hcov Fin.elim0 T hT
  let fib (s : Σ idx : Fin J, Fin (q idx) → ℝ) : Set (Fin M → ℝ) :=
    {y | Fin.append (Fin.append Fin.elim0 s.2) y ∈ W s.1}
  refine ⟨(𝒮.filter fun s ↦ (fib s).Nonempty).image fib,
    (by exact_mod_cast (Finset.card_image_le.trans (Finset.card_filter_le _ _)) :
      (_ : ℝ) ≤ (𝒮.card : ℝ)).trans hS_card, fun B hB ↦ ?_, fun y hy ↦ ?_⟩
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨fun y hy ↦ by
        have hm : Fin.append Fin.elim0 y ∘ Fin.natAdd 0 ∈ Z := hsub s.1 Fin.elim0 s.2 y hy
        rwa [append_comp_natAdd] at hm,
      b s.1, (isDefinableBlockFamily_iff.mp (hW s.1)).2 Fin.elim0 s.2 (Finset.mem_filter.mp hs).2⟩
  · have hZ_eq : {x : Fin M → ℝ | Fin.append Fin.elim0 x ∈ Z0} = Z := by
      ext x; change Fin.append Fin.elim0 x ∘ Fin.natAdd 0 ∈ Z ↔ x ∈ Z; rw [append_comp_natAdd]
    obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.mp (hS_cov (hZ_eq ▸ hy))
    exact Set.mem_iUnion₂.mpr ⟨fib s, Finset.mem_image_of_mem fib (Finset.mem_filter.mpr ⟨hs,
      ⟨y, hys⟩⟩), hys⟩

end OMinimalStructure

end PaperLib.Real
