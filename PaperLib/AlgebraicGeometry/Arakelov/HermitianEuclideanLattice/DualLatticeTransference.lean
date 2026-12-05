module

public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Algebra.Module.ZLattice.SuccessiveMinima

import TauCeti.Analysis.Convex.Gauge.Basic

import TauCeti.Analysis.Convex.Gauge.Rescale
/-!
# Euclidean Polar Dual Lattices and Gillet–Soulé Successive-Minima Transference

Following H. Gillet and C. Soulé (*Israel J. Math.* 74 (1991), 347–357) and J.-B. Bost (*Duke Math.
J.* 82 (1996), 21–70), this module develops the Euclidean polar dual lattice
$L^\vee := \{ y \in E \mid \forall x \in L,\; \langle x, y \rangle_{\mathbb{R}} \in \mathbb{Z} \}$
of a Hermitian vector bundle lattice over $\mathrm{Spec}(\mathbb{Z})$ and its successive-minima
transference theory: (1) contravariant Galois polarity, scaling $(c \cdot L)^\vee = c^{-1} L^\vee$,
and isometry equivariance; (2) Riesz biorthogonal dual basis, full-lattice discreteness/rank,
biduality $(L^\vee)^\vee = L$, and covolume reciprocity $\mathrm{covol}(L^\vee)\mathrm{covol}(L)=1$;
(3) Cauchy–Schwarz pairing lower bounds, Gillet–Soulé index transference
$\lambda_k(L)\lambda_{n+1-k}(L^\vee) \ge 1$ ($\lambda_1(L)\lambda_n(L^\vee) \ge 1$), and rank-one
reciprocity $\lambda_1(L)\lambda_1(L^\vee) = 1$; (4) self-duality of $\mathbb{Z}^n$, diagonal
lattices $\Lambda(\alpha,\beta)^\vee = \Lambda(\alpha^{-1},\beta^{-1})$, and planar unimodular
sharpness refuting $\lambda_1(L)\lambda_1(L^\vee) \ge 1$ via $\alpha = \sqrt{\varepsilon / 2} < 1$.

## Main declarations

- `ZLattice.polarDualLattice`, `ZLattice.mem_polarDualLattice_iff`,
  `ZLattice.polarDualLattice_galoisConnection`, `ZLattice.polarDualLattice_smul`.
- `ZLattice.polarDualBasis`, `ZLattice.polarDualChooseBasis`,
  `ZLattice.polarDualLattice_involutive`, `ZLattice.polarDualLattice_covolume_mul_covolume`.
- `ZLattice.polarDualLattice_one_le_norm_mul_norm`, `ZLattice.polarDualUnitBall`,
  `ZLattice.polarDualLattice_index_transference`, `ZLattice.polarDualLattice_transference`,
  `ZLattice.polarDualLattice_rank_one_reciprocity`.
- `ZLattice.polarDualStdLattice`, `ZLattice.polarDualDiagLattice`,
  `ZLattice.polarDualLattice_diagLattice`, `ZLattice.polarDualDiagLattice_exists_sharpness`.
-/

@[expose] public section

open MeasureTheory Metric Module Submodule
open scoped Matrix Pointwise Topology

namespace ZLattice

/-! ### Part 1: Euclidean Polar Dual Submodule, Galois Polarity, Scaling, and Isometries -/

section PolarDualBasic

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
/-- Euclidean polar dual submodule `{y : E | ∀ x ∈ L, ⟪x, y⟫_ℝ ∈ ℤ}` of `L : Submodule ℤ E`. -/
noncomputable def polarDualLattice (L : Submodule ℤ E) : Submodule ℤ E where
  carrier := {y : E | ∀ x ∈ L, ∃ k : ℤ, inner ℝ x y = (k : ℝ)}
  zero_mem' _ _ := ⟨0, by simp⟩
  add_mem' {y₁ y₂} hy₁ hy₂ x hx := by
    obtain ⟨k₁, hk₁⟩ := hy₁ x hx
    obtain ⟨k₂, hk₂⟩ := hy₂ x hx
    exact ⟨k₁ + k₂, by rw [inner_add_right, hk₁, hk₂, Int.cast_add]⟩
  smul_mem' m {y} hy x hx := by
    obtain ⟨k, hk⟩ := hy x hx
    exact ⟨m * k, by rw [← Int.cast_smul_eq_zsmul ℝ m y, real_inner_smul_right, hk, Int.cast_mul]⟩

/-- Membership in `polarDualLattice L` means integral real inner pairing with all vectors of `L`. -/
@[simp] theorem mem_polarDualLattice_iff {L : Submodule ℤ E} {y : E} :
    y ∈ polarDualLattice L ↔ ∀ x ∈ L, ∃ k : ℤ, inner ℝ x y = (k : ℝ) := Iff.rfl

/-- Prefix-uniform membership characterization of `polarDualLattice L`. -/
theorem polarDualLattice_mem_iff {L : Submodule ℤ E} {y : E} :
    y ∈ polarDualLattice L ↔ ∀ x ∈ L, ∃ k : ℤ, inner ℝ x y = (k : ℝ) := Iff.rfl

/-- The polar dual of the zero submodule `{0}` is the entire ambient space `E`. -/
@[simp] theorem polarDualLattice_bot : polarDualLattice (⊥ : Submodule ℤ E) = ⊤ := by
  ext y
  simp only [mem_polarDualLattice_iff, Submodule.mem_bot, Submodule.mem_top, iff_true]
  rintro _ rfl
  exact ⟨0, by simp⟩

/-- The polar dual of the full ambient space `E` (viewed as a `ℤ`-submodule) is `{0}`. -/
@[simp] theorem polarDualLattice_top : polarDualLattice (⊤ : Submodule ℤ E) = ⊥ := by
  ext y
  simp only [mem_polarDualLattice_iff, Submodule.mem_top, forall_true_left, Submodule.mem_bot]
  refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
  · by_contra hy0
    have hnorm : ‖y‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy0)
    obtain ⟨k, hk⟩ := hy ((2 * ‖y‖ ^ 2)⁻¹ • y)
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mul_inv, mul_assoc,
      inv_mul_cancel₀ hnorm, mul_one] at hk
    have htwo : ((1 : ℤ) : ℝ) = ((2 * k : ℤ) : ℝ) := by
      push_cast
      linarith
    have hone : (1 : ℤ) = 2 * k := Int.cast_injective htwo
    omega
  · subst hy
    exact fun _ ↦ ⟨0, by simp⟩

/-- Inclusion of `ℤ`-submodules reverses under `polarDualLattice`. -/
theorem polarDualLattice_le_of_le {L₁ L₂ : Submodule ℤ E} (h : L₁ ≤ L₂) :
    polarDualLattice L₂ ≤ polarDualLattice L₁ := fun _ hy x hx ↦ hy x (h hx)

/-- `polarDualLattice` is antitone on `Submodule ℤ E`. -/
theorem polarDualLattice_antitone : Antitone (polarDualLattice (E := E)) :=
  fun _ _ h ↦ polarDualLattice_le_of_le h

/-- Symmetry of the real inner product makes `L₁ ≤ polarDualLattice L₂` symmetric in `L₁, L₂`. -/
theorem polarDualLattice_le_comm {L₁ L₂ : Submodule ℤ E} :
    L₁ ≤ polarDualLattice L₂ ↔ L₂ ≤ polarDualLattice L₁ := by
  refine ⟨fun h y hy x hx ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h hx y hy
    exact ⟨k, by rwa [real_inner_comm]⟩
  · obtain ⟨k, hk⟩ := h hy x hx
    exact ⟨k, by rwa [real_inner_comm]⟩

/-- `polarDualLattice` defines an antitone Galois connection on `Submodule ℤ E`. -/
theorem polarDualLattice_galoisConnection :
    GaloisConnection (OrderDual.toDual ∘ polarDualLattice (E := E))
      (polarDualLattice (E := E) ∘ OrderDual.ofDual) := fun _ _ ↦ polarDualLattice_le_comm.symm

/-- Every `ℤ`-submodule is contained in its double polar dual. -/
theorem polarDualLattice_le_bidual (L : Submodule ℤ E) :
    L ≤ polarDualLattice (polarDualLattice L) := polarDualLattice_le_comm.mpr le_rfl

/-- Polar duality sends joins (`L₁ ⊔ L₂`) to meets (`polarDualLattice L₁ ⊓ polarDualLattice L₂`). -/
@[simp] theorem polarDualLattice_sup (L₁ L₂ : Submodule ℤ E) :
    polarDualLattice (L₁ ⊔ L₂) = polarDualLattice L₁ ⊓ polarDualLattice L₂ :=
  le_antisymm
    (le_inf (polarDualLattice_le_of_le le_sup_left) (polarDualLattice_le_of_le le_sup_right))
    (polarDualLattice_le_comm.mp (sup_le (polarDualLattice_le_comm.mpr inf_le_left)
      (polarDualLattice_le_comm.mpr inf_le_right)))

/-- Applying `polarDualLattice` three times reduces to a single application. -/
@[simp] theorem polarDualLattice_triple (L : Submodule ℤ E) :
    polarDualLattice (polarDualLattice (polarDualLattice L)) = polarDualLattice L :=
  le_antisymm (polarDualLattice_le_of_le (polarDualLattice_le_bidual L))
    (polarDualLattice_le_bidual (polarDualLattice L))

/-- Homothety scaling law: for `c ≠ 0`, `(c • L)^∨ = c⁻¹ • L^∨`. -/
theorem polarDualLattice_smul (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    polarDualLattice (c • L) = c⁻¹ • polarDualLattice L := by
  ext y
  rw [Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨fun hy ↦ ⟨c • y, fun x hx ↦ ?_, inv_smul_smul₀ hc y⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hy (c • x) (Submodule.smul_mem_pointwise_smul x c L hx)
    exact ⟨k, by rw [real_inner_smul_right, ← real_inner_smul_left, hk]⟩
  · rintro ⟨z, hz, rfl⟩ w hw
    obtain ⟨x, hx, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists w c L).mp hw
    obtain ⟨k, hk⟩ := hz x hx
    exact ⟨k, by
      rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc, one_mul,
        hk]⟩

/-- Forward linear-isometry equivariance of `polarDualLattice` along `e : E ≃ₗᵢ[ℝ] F`. -/
@[simp] theorem polarDualLattice_map_linearIsometryEquiv (L : Submodule ℤ E) (e : E ≃ₗᵢ[ℝ] F) :
    polarDualLattice (L.map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ)) =
      (polarDualLattice L).map (e.toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
  ext z
  simp only [mem_polarDualLattice_iff, Submodule.mem_map, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  refine ⟨fun hz ↦ ⟨e.symm z, fun x hx ↦ ?_, e.apply_symm_apply z⟩, ?_⟩
  · obtain ⟨k, hk⟩ := hz (e x) ⟨x, hx, rfl⟩
    exact ⟨k, by rw [← e.inner_map_map x (e.symm z), e.apply_symm_apply, hk]⟩
  · rintro ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := hy x hx
    exact ⟨k, by rw [e.inner_map_map, hk]⟩

/-- Pullback linear-isometry equivariance of `polarDualLattice` under `ZLattice.comap`. -/
@[simp] theorem polarDualLattice_comap_linearIsometryEquiv (L : Submodule ℤ E) (e : F ≃ₗᵢ[ℝ] E) :
    polarDualLattice (ZLattice.comap ℝ L e.toLinearEquiv.toLinearMap) =
      ZLattice.comap ℝ (polarDualLattice L) e.toLinearEquiv.toLinearMap := by
  ext y
  simp only [ZLattice.comap, Submodule.mem_comap, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, mem_polarDualLattice_iff]
  refine ⟨fun hy x hx ↦ ?_, fun hy x hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hy (e.symm x) (by simpa using hx)
    refine ⟨k, ?_⟩
    calc
      inner ℝ x (e y) = inner ℝ (e (e.symm x)) (e y) := by rw [e.apply_symm_apply]
      _ = inner ℝ (e.symm x) y := e.inner_map_map (e.symm x) y
      _ = (k : ℝ) := hk
  · obtain ⟨k, hk⟩ := hy (e x) hx
    exact ⟨k, by rw [← e.inner_map_map x y, hk]⟩

end PolarDualBasic

/-! ### Part 2: Riesz Dual Basis, Full-Lattice Structure, Biduality, and Covolume Duality -/

section RieszDualBasis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Fréchet–Riesz vector representing the `j`-th coordinate functional `B.coord j` of `B`. -/
noncomputable def polarDualCoordVec {ι : Type*} (B : Basis ι ℝ E) (j : ι) : E :=
  (InnerProductSpace.toDual ℝ E).symm (LinearMap.toContinuousLinearMap (B.coord j))

/-- Pairing `x : E` against `polarDualCoordVec B j` extracts the coordinate `B.repr x j`. -/
@[simp] theorem polarDualCoordVec_inner_right {ι : Type*} (B : Basis ι ℝ E) (x : E) (j : ι) :
    inner ℝ x (polarDualCoordVec B j) = B.repr x j := by
  rw [real_inner_comm, polarDualCoordVec, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Biorthogonality of `B` and `polarDualCoordVec B`. -/
theorem polarDualCoordVec_inner_basis {ι : Type*} [DecidableEq ι] (B : Basis ι ℝ E) (i j : ι) :
    inner ℝ (B i) (polarDualCoordVec B j) = if i = j then 1 else 0 := by
  rw [polarDualCoordVec_inner_right, Basis.repr_self, Finsupp.single_apply]

/-- The Riesz dual `ℝ`-basis `B^∨` of `E` biorthogonal to a finite `ℝ`-basis `B : Basis ι ℝ E`. -/
noncomputable def polarDualBasis {ι : Type*} [Fintype ι] (B : Basis ι ℝ E) : Basis ι ℝ E :=
  Basis.ofEquivFun
    { toFun := fun y i ↦ inner ℝ (B i) y
      invFun := fun c ↦ ∑ j, c j • polarDualCoordVec B j
      left_inv := fun y ↦ by
        dsimp only
        refine ext_inner_left ℝ fun x ↦ ?_
        rw [inner_sum]
        have hsum : ∑ j, inner ℝ x (inner ℝ (B j) y • polarDualCoordVec B j) =
            ∑ j, B.repr x j * inner ℝ (B j) y :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [real_inner_smul_right, polarDualCoordVec_inner_right, mul_comm]
        rw [hsum]
        conv_rhs => rw [← B.sum_repr x]
        rw [sum_inner]
        exact Finset.sum_congr rfl fun j _ ↦ (real_inner_smul_left (B j) y (B.repr x j)).symm
      right_inv := fun c ↦ by
        classical
        dsimp only
        funext i
        rw [inner_sum]
        have hsum : ∑ j, inner ℝ (B i) (c j • polarDualCoordVec B j) =
            ∑ j, if i = j then c j else 0 :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [real_inner_smul_right, polarDualCoordVec_inner_basis, mul_boole]
        rw [hsum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
      map_add' := fun y₁ y₂ ↦ funext fun i ↦ inner_add_right (B i) y₁ y₂
      map_smul' := fun r y ↦ funext fun i ↦ real_inner_smul_right (B i) y r }

/-- The `i`-th coordinate of `y` in `polarDualBasis B` is `inner ℝ (B i) y`. -/
@[simp] theorem polarDualBasis_repr_apply {ι : Type*} [Fintype ι] (B : Basis ι ℝ E) (y : E)
    (i : ι) : (polarDualBasis B).repr y i = inner ℝ (B i) y := rfl

/-- Evaluating `polarDualBasis B` at `j` recovers `polarDualCoordVec B j`. -/
@[simp] theorem polarDualBasis_apply {ι : Type*} [Fintype ι] (B : Basis ι ℝ E) (j : ι) :
    polarDualBasis B j = polarDualCoordVec B j := by
  classical
  refine InnerProductSpace.ext_inner_left_basis B fun i ↦ ?_
  rw [← polarDualBasis_repr_apply B (polarDualBasis B j) i, Basis.repr_self, Finsupp.single_apply,
    polarDualCoordVec_inner_basis]
  rcases eq_or_ne j i with rfl | hij
  · rfl
  · rw [ite_eq_right hij, ite_eq_right hij.symm]

private theorem polarDualBasis_involutive {ι : Type*} [Fintype ι] (B : Basis ι ℝ E) :
    polarDualBasis (polarDualBasis B) = B := by
  classical
  ext i
  refine InnerProductSpace.ext_inner_left_basis (polarDualBasis B) fun j ↦ ?_
  have hL : inner ℝ (polarDualBasis B j) (polarDualBasis (polarDualBasis B) i) =
      if j = i then 1 else 0 := by
    rw [polarDualBasis_apply (polarDualBasis B) i, polarDualCoordVec_inner_basis]
  have hR : inner ℝ (polarDualBasis B j) (B i) = if i = j then 1 else 0 := by
    rw [real_inner_comm, polarDualBasis_apply B j, polarDualCoordVec_inner_basis B i j]
  rw [hL, hR]
  rcases eq_or_ne j i with rfl | hij
  · rfl
  · rw [ite_eq_right hij, ite_eq_right hij.symm]

/-- The polar dual of `Submodule.span ℤ (Set.range B)` is `Submodule.span ℤ (Set.range B^∨)`. -/
theorem polarDualLattice_eq_span_polarDualBasis {ι : Type*} [Fintype ι] (B : Basis ι ℝ E) :
    polarDualLattice (Submodule.span ℤ (Set.range B)) =
      Submodule.span ℤ (Set.range (polarDualBasis B)) := by
  ext y
  rw [mem_polarDualLattice_iff, (polarDualBasis B).mem_span_iff_repr_mem ℤ]
  refine ⟨fun hy i ↦ ?_, fun hy x hx ↦ ?_⟩
  · obtain ⟨k, hk⟩ := hy (B i) (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨k, hk.symm⟩
  · choose m hm using (B.mem_span_iff_repr_mem ℤ x).mp hx
    choose k hk using hy
    simp only [eq_intCast, polarDualBasis_repr_apply] at hm hk
    refine ⟨∑ i, m i * k i, ?_⟩
    conv_lhs => rw [← B.sum_repr x]
    rw [sum_inner, Int.cast_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, ← hm i, ← hk i, Int.cast_mul]

/-- Vectors in `E` biorthogonal to `Module.Free.chooseBasis ℤ L` for a full lattice `L`. -/
noncomputable def polarDualChooseBasisVec (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : Module.Free.ChooseBasisIndex ℤ L → E :=
  polarDualBasis ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)

/-- Biorthogonality of `Module.Free.chooseBasis ℤ L` and `polarDualChooseBasisVec L`. -/
theorem polarDualChooseBasisVec_inner (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    [DecidableEq (Module.Free.ChooseBasisIndex ℤ L)] (i j : Module.Free.ChooseBasisIndex ℤ L) :
    inner ℝ (Module.Free.chooseBasis ℤ L i : E) (polarDualChooseBasisVec L j) =
      if i = j then 1 else 0 := by
  rw [polarDualChooseBasisVec, polarDualBasis_apply,
    ← (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_apply ℝ L i, polarDualCoordVec_inner_basis]

/-- `polarDualLattice L` equals the `ℤ`-span of `polarDualChooseBasisVec L`. -/
theorem polarDualLattice_eq_span_chooseBasis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    polarDualLattice L = Submodule.span ℤ (Set.range (polarDualChooseBasisVec L)) := by
  conv_lhs => rw [← (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L]
  exact polarDualLattice_eq_span_polarDualBasis ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)

/-- Canonical biorthogonal `ℤ`-basis of `polarDualLattice L` dual to `chooseBasis ℤ L`. -/
noncomputable def polarDualChooseBasis (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    Basis (Module.Free.ChooseBasisIndex ℤ L) ℤ (polarDualLattice L) :=
  ((polarDualBasis ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)).restrictScalars ℤ).map
    (LinearEquiv.ofEq _ _ (polarDualLattice_eq_span_chooseBasis L).symm)

/-- Coercing `polarDualChooseBasis L j` into `E` yields `polarDualChooseBasisVec L j`. -/
@[simp] theorem polarDualChooseBasis_coe (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (j : Module.Free.ChooseBasisIndex ℤ L) :
    (polarDualChooseBasis L j : E) = polarDualChooseBasisVec L j := by
  rw [polarDualChooseBasis, Basis.map_apply]
  exact (polarDualBasis ((Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)).restrictScalars_apply
    ℤ j

/-- The polar dual of a full `ℤ`-lattice carries the discrete topology. -/
theorem polarDualLattice_discreteTopology (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : DiscreteTopology (polarDualLattice L) := by
  rw [polarDualLattice_eq_span_chooseBasis L, polarDualChooseBasisVec]
  infer_instance

/-- The polar dual of a full `ℤ`-lattice spans `E` over `ℝ` (`IsZLattice ℝ`). -/
theorem polarDualLattice_isZLattice (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    @IsZLattice ℝ _ E _ _ (polarDualLattice L) (polarDualLattice_discreteTopology L) := by
  let _ : DiscreteTopology (polarDualLattice L) := polarDualLattice_discreteTopology L
  refine ⟨?_⟩
  rw [polarDualLattice_eq_span_chooseBasis L, polarDualChooseBasisVec]
  exact ZSpan.span_top _

/-- Biduality / involutivity: for a full `ℤ`-lattice `L` in `E`, `(L^∨)^∨ = L`. -/
@[simp] theorem polarDualLattice_involutive (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : polarDualLattice (polarDualLattice L) = L := by
  let B := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L
  rw [← (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ L,
    polarDualLattice_eq_span_polarDualBasis B,
    polarDualLattice_eq_span_polarDualBasis (polarDualBasis B), polarDualBasis_involutive B]

end RieszDualBasis

section CovolumeDuality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
/-- Covolume reciprocity: `covolume (polarDualLattice L) volume * covolume L volume = 1`. -/
theorem polarDualLattice_covolume_mul_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.covolume (polarDualLattice L) volume * ZLattice.covolume L volume = 1 := by
  classical
  let _ : DiscreteTopology (polarDualLattice L) := polarDualLattice_discreteTopology L
  have _ : IsZLattice ℝ (polarDualLattice L) := polarDualLattice_isZLattice L
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  let bDual := polarDualChooseBasis L
  let BDual := polarDualBasis B
  have hcard : finrank ℝ E = Fintype.card (Module.Free.ChooseBasisIndex ℤ L) := by
    rw [← ZLattice.rank ℝ L, finrank_eq_card_basis b]
  let o : OrthonormalBasis (Module.Free.ChooseBasisIndex ℤ L) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard.symm).symm
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, o.volume_parallelepiped, ENNReal.toReal_one]
  have hcovL : ZLattice.covolume L volume = |o.toBasis.det B| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal L volume b o.toBasis, hvol, mul_one]
    exact congrArg (|o.toBasis.det ·|) (funext fun i ↦ (b.ofZLatticeBasis_apply ℝ L i).symm)
  have hcovD : ZLattice.covolume (polarDualLattice L) volume = |o.toBasis.det BDual| := by
    rw [ZLattice.covolume_eq_det_mul_measureReal (polarDualLattice L) volume bDual o.toBasis, hvol,
      mul_one]
    exact congrArg (|o.toBasis.det ·|) (funext fun j ↦ polarDualChooseBasis_coe L j)
  have hmat : (o.toBasis.toMatrix B)ᵀ * o.toBasis.toMatrix BDual = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : ∑ k, (o.toBasis.toMatrix B)ᵀ i k * o.toBasis.toMatrix BDual k j =
        ∑ k, inner ℝ (B i) (o k) * inner ℝ (o k) (BDual j) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.toMatrix_apply,
          o.coe_toBasis_repr_apply, o.coe_toBasis_repr_apply, o.repr_apply_apply,
          o.repr_apply_apply, real_inner_comm (B i) (o k)]
    rw [hsum, o.sum_inner_mul_inner, polarDualBasis_apply, polarDualCoordVec_inner_basis]
  have hdet : o.toBasis.det BDual * o.toBasis.det B = 1 := by
    rw [mul_comm, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose (o.toBasis.toMatrix B),
      ← Matrix.det_mul, hmat, Matrix.det_one]
  rw [hcovD, hcovL, ← abs_mul, hdet, abs_one]

/-- Inverse covolume reciprocity: `covolume (L^∨) = (covolume L)⁻¹`. -/
@[simp] theorem polarDualLattice_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    ZLattice.covolume (polarDualLattice L) volume = (ZLattice.covolume L volume)⁻¹ :=
  eq_inv_of_mul_eq_one_left (polarDualLattice_covolume_mul_covolume L)

/-- Arakelov degree reciprocity: `-log covolume (L^∨) = log covolume L`. -/
theorem polarDualLattice_neg_log_covolume (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] :
    -Real.log (ZLattice.covolume (polarDualLattice L) volume) =
      Real.log (ZLattice.covolume L volume) := by
  rw [polarDualLattice_covolume, Real.log_inv, neg_neg]

end CovolumeDuality

/-! ### Part 3: Cauchy–Schwarz Integrality Bound and Successive-Minima Transference -/

section PairingBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Non-orthogonal pairing bound: `x ∈ L`, `y ∈ L^∨`, `inner ℝ x y ≠ 0` imply `1 ≤ |⟪x, y⟫|`. -/
theorem polarDualLattice_one_le_abs_inner {L : Submodule ℤ E} {x y : E} (hx : x ∈ L)
    (hy : y ∈ polarDualLattice L) (hxy : inner ℝ x y ≠ 0) : 1 ≤ |inner ℝ x y| := by
  obtain ⟨k, hk⟩ := hy x hx
  have hk0 : k ≠ 0 := fun h0 ↦ hxy (by rw [hk, h0, Int.cast_zero])
  have habsR : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
  rwa [← hk] at habsR

/-- Cauchy–Schwarz pairing bound: non-orthogonal `x ∈ L`, `y ∈ L^∨` satisfy `1 ≤ ‖x‖ * ‖y‖`. -/
theorem polarDualLattice_one_le_norm_mul_norm {L : Submodule ℤ E} {x y : E} (hx : x ∈ L)
    (hy : y ∈ polarDualLattice L) (hxy : inner ℝ x y ≠ 0) : 1 ≤ ‖x‖ * ‖y‖ :=
  (polarDualLattice_one_le_abs_inner hx hy hxy).trans (abs_real_inner_le_norm x y)

/-- Contrapositive orthogonality: `x ∈ L`, `y ∈ L^∨`, `‖x‖ * ‖y‖ < 1` force `inner ℝ x y = 0`. -/
theorem polarDualLattice_inner_eq_zero_of_norm_mul_lt_one {L : Submodule ℤ E} {x y : E}
    (hx : x ∈ L) (hy : y ∈ polarDualLattice L) (hlt : ‖x‖ * ‖y‖ < 1) : inner ℝ x y = 0 := by
  by_contra hne
  exact hlt.not_ge (polarDualLattice_one_le_norm_mul_norm hx hy hne)

end PairingBounds

section UnitBallAndTransference

/-- The unit closed ball `closedBall 0 1` in `E`, packaged as a `ConvexBody E`. -/
noncomputable def polarDualUnitBall (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ConvexBody E where
  carrier := Metric.closedBall 0 1
  convex' := convex_closedBall 0 1
  isCompact' := isCompact_closedBall 0 1
  nonempty' := Metric.nonempty_closedBall.2 zero_le_one

/-- The underlying set of `polarDualUnitBall E` is `Metric.closedBall 0 1`. -/
@[simp] theorem polarDualUnitBall_coe (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ((polarDualUnitBall E : ConvexBody E) : Set E) = Metric.closedBall 0 1 := rfl

/-- Membership in `polarDualUnitBall E` is `‖x‖ ≤ 1`. -/
@[simp] theorem polarDualUnitBall_mem_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {x : E} : x ∈ polarDualUnitBall E ↔ ‖x‖ ≤ 1 := mem_closedBall_zero_iff

/-- The origin lies in the interior of `polarDualUnitBall E`. -/
theorem polarDualUnitBall_zero_mem_interior (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : (0 : E) ∈ interior (polarDualUnitBall E : Set E) :=
  mem_interior.2 ⟨Metric.ball 0 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
    Metric.mem_ball_self zero_lt_one⟩

/-- For `t ≥ 0`, membership in `t • polarDualUnitBall E` is equivalent to `‖x‖ ≤ t`. -/
theorem polarDualUnitBall_mem_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {t : ℝ} (ht : 0 ≤ t) {x : E} :
    x ∈ t • (polarDualUnitBall E : Set E) ↔ ‖x‖ ≤ t := by
  rw [polarDualUnitBall_coe]
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg ht]
    exact mul_le_of_le_one_right ht (mem_closedBall_zero_iff.mp hz)
  · rcases ht.eq_or_lt with rfl | htpos
    · have hx0 : x = 0 := norm_le_zero_iff.mp hx
      subst hx0
      exact ⟨0, mem_closedBall_zero_iff.mpr (by simp), by simp⟩
    · refine ⟨t⁻¹ • x, ?_, smul_inv_smul₀ htpos.ne' x⟩
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht)]
      exact inv_mul_le_one_of_le₀ hx ht

/-- The Minkowski gauge of `polarDualUnitBall E` is the norm `‖x‖`. -/
theorem polarDualUnitBall_gauge {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (x : E) : gauge (polarDualUnitBall E : Set E) x = ‖x‖ := by
  simp only [polarDualUnitBall_coe, zero_le_one, gauge_closedBall, div_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gillet–Soulé / Kronecker index transference: `1 ≤ λ_{i+1}(L) * λ_{n-i}(L^∨)`. -/
theorem polarDualLattice_index_transference (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (i : Fin (finrank ℝ E)) :
    1 ≤ ZLattice.successiveMin L (polarDualUnitBall E) i *
      ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E)
        ⟨finrank ℝ E - 1 - i.1, Nat.lt_of_le_of_lt (Nat.sub_le _ _)
          (Nat.sub_lt i.pos zero_lt_one)⟩ := by
  let _ : DiscreteTopology (polarDualLattice L) := polarDualLattice_discreteTopology L
  have _ : IsZLattice ℝ (polarDualLattice L) := polarDualLattice_isZLattice L
  have hB := polarDualUnitBall_zero_mem_interior E
  obtain ⟨a, ha, haL⟩ := ZLattice.exists_linearIndependent_gauge_eq_successiveMin L hB
  obtain ⟨b, hb, hbL⟩ :=
    exists_linearIndependent_gauge_eq_successiveMin (polarDualLattice L) hB
  have hi : i.1 < finrank ℝ E := i.isLt
  let f : Fin (i.1 + 1) → Fin (finrank ℝ E) := fun r ↦ ⟨r.1, by omega⟩
  let g : Fin (finrank ℝ E - i.1) → Fin (finrank ℝ E) := fun s ↦ ⟨s.1, by omega⟩
  let u : Fin (i.1 + 1) → E := a ∘ f
  let w : Fin (finrank ℝ E - i.1) → E := b ∘ g
  have hu : LinearIndependent ℝ u := ha.comp f fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hw : LinearIndependent ℝ w := hb.comp g fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have hex : ∃ (r : Fin (i.1 + 1)) (s : Fin (finrank ℝ E - i.1)), inner ℝ (u r) (w s) ≠ 0 := by
    by_contra! horth
    let U := Submodule.span ℝ (Set.range u)
    let W := Submodule.span ℝ (Set.range w)
    have hUW : U ≤ Wᗮ := by
      rw [Submodule.span_le]
      rintro _ ⟨r, rfl⟩
      rw [SetLike.mem_coe, W.mem_orthogonal]
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [inner_add_left, h₁, h₂, add_zero])
        (fun _ _ _ h₀ ↦ by rw [real_inner_smul_left, h₀, mul_zero]) hz
      rintro _ ⟨s, rfl⟩
      rw [real_inner_comm]
      exact horth r s
    have hle : finrank ℝ U ≤ finrank ℝ Wᗮ := Submodule.finrank_mono hUW
    have hdimU : finrank ℝ U = i.1 + 1 := (finrank_span_eq_card hu).trans (Fintype.card_fin _)
    have hdimW : finrank ℝ W = finrank ℝ E - i.1 :=
      (finrank_span_eq_card hw).trans (Fintype.card_fin _)
    have horth_dim : finrank ℝ W + finrank ℝ Wᗮ = finrank ℝ E := W.finrank_add_finrank_orthogonal
    omega
  obtain ⟨r, s, hrs⟩ := hex
  have h1 : 1 ≤ ‖u r‖ * ‖w s‖ :=
    polarDualLattice_one_le_norm_mul_norm (haL (f r)).1 (hbL (g s)).1 hrs
  have hnorm_u : ‖u r‖ = ZLattice.successiveMin L (polarDualUnitBall E) (f r) := by
    simpa only [u, Function.comp_apply, polarDualUnitBall_gauge] using (haL (f r)).2
  have hnorm_w : ‖w s‖ = ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E) (g s) :=
    by simpa only [w, Function.comp_apply, polarDualUnitBall_gauge] using (hbL (g s)).2
  have hle_u : ZLattice.successiveMin L (polarDualUnitBall E) (f r) ≤
      ZLattice.successiveMin L (polarDualUnitBall E) i :=
    ZLattice.monotone_successiveMin L hB (Fin.le_def.2 (Nat.lt_succ_iff.mp r.isLt))
  have hle_w : ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E) (g s) ≤
      ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E)
        ⟨finrank ℝ E - 1 - i.1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.sub_lt i.pos zero_lt_one)⟩ :=
    ZLattice.monotone_successiveMin (polarDualLattice L) hB (Fin.le_def.2 (by
      change s.1 ≤ finrank ℝ E - 1 - i.1
      omega))
  rw [hnorm_u, hnorm_w] at h1
  exact h1.trans (mul_le_mul hle_u hle_w (ZLattice.successiveMin_nonneg _ _ _)
    (ZLattice.successiveMin_nonneg _ _ _))

/-- Gillet–Soulé / Banaszczyk lower transference: `1 ≤ λ_1(L) * λ_n(L^∨)` for `finrank ℝ E ≥ 1`. -/
theorem polarDualLattice_transference (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (hn : 0 < finrank ℝ E) :
    1 ≤ ZLattice.successiveMin L (polarDualUnitBall E) ⟨0, hn⟩ *
      ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E)
        ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ := by
  simpa using polarDualLattice_index_transference L ⟨0, hn⟩

/-- Body-polymorphic transference bound for any `K : ConvexBody E` with `K = closedBall 0 1`. -/
theorem polarDualLattice_transference_of_eq_closedBall (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {K : ConvexBody E} (hK : (K : Set E) = Metric.closedBall 0 1)
    (hn : 0 < finrank ℝ E) :
    1 ≤ ZLattice.successiveMin L K ⟨0, hn⟩ *
      ZLattice.successiveMin (polarDualLattice L) K ⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ :=
  by
  have hKB : K = polarDualUnitBall E := ConvexBody.ext hK
  rw [hKB]
  exact polarDualLattice_transference L hn

/-- Rank-one exact reciprocity: when `finrank ℝ E = 1`, `λ_1(L) * λ_1(L^∨) = 1`. -/
theorem polarDualLattice_rank_one_reciprocity (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (h1 : finrank ℝ E = 1) :
    ZLattice.successiveMin L (polarDualUnitBall E) ⟨0, by omega⟩ *
      ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E) ⟨0, by omega⟩ = 1 := by
  classical
  let _ : DiscreteTopology (polarDualLattice L) := polarDualLattice_discreteTopology L
  have _ : IsZLattice ℝ (polarDualLattice L) := polarDualLattice_isZLattice L
  have hn : 0 < finrank ℝ E := by omega
  have hlow : 1 ≤ ZLattice.successiveMin L (polarDualUnitBall E) ⟨0, hn⟩ *
      ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E) ⟨0, hn⟩ := by
    have htr := polarDualLattice_transference L hn
    have hidx : (⟨finrank ℝ E - 1, Nat.sub_lt hn zero_lt_one⟩ : Fin (finrank ℝ E)) = ⟨0, hn⟩ :=
      Fin.ext (by simp [h1])
    rwa [hidx] at htr
  refine le_antisymm ?_ hlow
  let b := Module.Free.chooseBasis ℤ L
  let B := b.ofZLatticeBasis ℝ L
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ L) = 1 := by
    rw [← finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ L, h1]
  have _ : Nonempty (Module.Free.ChooseBasisIndex ℤ L) := Fintype.card_pos_iff.mp (by omega)
  let i₀ : Module.Free.ChooseBasisIndex ℤ L := Classical.arbitrary _
  let v : E := B i₀
  let w : E := polarDualBasis B i₀
  have hvL : v ∈ L := b.ofZLatticeBasis_span ℝ L ▸ Submodule.subset_span ⟨i₀, rfl⟩
  have hwL : w ∈ polarDualLattice L := by
    rw [← b.ofZLatticeBasis_span ℝ L, polarDualLattice_eq_span_polarDualBasis B]
    exact Submodule.subset_span ⟨i₀, rfl⟩
  have hvw_inner : inner ℝ v w = 1 := by
    dsimp only [v, w]
    rw [polarDualBasis_apply, polarDualCoordVec_inner_basis, ite_eq_left rfl]
  have hv0 : v ≠ 0 := B.ne_zero i₀
  have hw0 : w ≠ 0 := (polarDualBasis B).ne_zero i₀
  have hspan_v : Submodule.span ℝ ({v} : Set E) = ⊤ :=
    Submodule.eq_top_of_finrank_eq ((finrank_span_singleton hv0).trans h1.symm)
  obtain ⟨c, hcw⟩ := Submodule.mem_span_singleton.mp (hspan_v ▸ Submodule.mem_top : w ∈ _)
  have hc_mul : c * ‖v‖ ^ 2 = 1 := by
    rwa [← hcw, real_inner_smul_right, real_inner_self_eq_norm_sq] at hvw_inner
  have hc_pos : 0 < c := by nlinarith [pow_pos (norm_pos_iff.mpr hv0) 2]
  have hnorm_prod : ‖v‖ * ‖w‖ = 1 := by
    rw [← hcw, norm_smul, Real.norm_of_nonneg hc_pos.le]
    nlinarith
  have hB := polarDualUnitBall_zero_mem_interior E
  have hle_v : ZLattice.successiveMin L (polarDualUnitBall E) ⟨0, hn⟩ ≤ ‖v‖ :=
    (ZLattice.successiveMin_zero_le_iff L hB hn (norm_nonneg v)).mpr
      ⟨v, hvL, hv0, (polarDualUnitBall_mem_smul_iff (norm_nonneg v)).mpr le_rfl⟩
  have hle_w : ZLattice.successiveMin (polarDualLattice L) (polarDualUnitBall E) ⟨0, hn⟩ ≤ ‖w‖ :=
    (ZLattice.successiveMin_zero_le_iff (polarDualLattice L) hB hn (norm_nonneg w)).mpr
      ⟨w, hwL, hw0, (polarDualUnitBall_mem_smul_iff (norm_nonneg w)).mpr le_rfl⟩
  exact (mul_le_mul hle_v hle_w (ZLattice.successiveMin_nonneg _ _ _) (norm_nonneg v)).trans_eq
    hnorm_prod

end UnitBallAndTransference

/-! ### Part 4: Self-Dual `ℤⁿ`, Planar Diagonal Lattices, and Dimension-2 Sharpness -/

section OrthonormalAndStdLattice

/-- The `ℤ`-span of any finite orthonormal basis of `E` is self-dual under `polarDualLattice`. -/
@[simp] theorem polarDualLattice_span_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (o : OrthonormalBasis ι ℝ E) :
    polarDualLattice (Submodule.span ℤ (Set.range o)) = Submodule.span ℤ (Set.range o) := by
  have : FiniteDimensional ℝ E := o.toBasis.finiteDimensional_of_finite
  classical
  have ho : polarDualBasis o.toBasis = o.toBasis := by
    ext j
    refine InnerProductSpace.ext_inner_left_basis o.toBasis fun i ↦ ?_
    rw [polarDualBasis_apply, polarDualCoordVec_inner_basis, OrthonormalBasis.coe_toBasis,
      o.inner_eq_ite]
  rw [← o.coe_toBasis, polarDualLattice_eq_span_polarDualBasis o.toBasis, ho]

/-- The standard self-dual Euclidean integer lattice `ℤⁿ ⊆ EuclideanSpace ℝ (Fin n)`. -/
noncomputable def polarDualStdLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ))

/-- `polarDualStdLattice n` carries the discrete topology. -/
theorem polarDualStdLattice_discreteTopology (n : ℕ) :
    DiscreteTopology (polarDualStdLattice n) := by
  rw [polarDualStdLattice, ← (EuclideanSpace.basisFun (Fin n) ℝ).coe_toBasis]
  infer_instance

/-- `polarDualStdLattice n` spans `EuclideanSpace ℝ (Fin n)` over `ℝ`. -/
theorem polarDualStdLattice_isZLattice (n : ℕ) :
    @IsZLattice ℝ _ (EuclideanSpace ℝ (Fin n)) _ _ (polarDualStdLattice n)
      (polarDualStdLattice_discreteTopology n) := by
  let _ : DiscreteTopology (polarDualStdLattice n) := polarDualStdLattice_discreteTopology n
  refine ⟨?_⟩
  rw [polarDualStdLattice, ← (EuclideanSpace.basisFun (Fin n) ℝ).coe_toBasis]
  exact ZSpan.span_top _

/-- Self-duality of `ℤⁿ`: `polarDualLattice (polarDualStdLattice n) = polarDualStdLattice n`. -/
@[simp] theorem polarDualLattice_stdLattice (n : ℕ) :
    polarDualLattice (polarDualStdLattice n) = polarDualStdLattice n :=
  polarDualLattice_span_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ)

/-- `polarDualStdLattice n` is unimodular (`covolume = 1`). -/
@[simp] theorem polarDualStdLattice_covolume (n : ℕ) :
    ZLattice.covolume (polarDualStdLattice n) volume = 1 := by
  let _ : DiscreteTopology (polarDualStdLattice n) := polarDualStdLattice_discreteTopology n
  have _ : IsZLattice ℝ (polarDualStdLattice n) := polarDualStdLattice_isZLattice n
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let B := o.toBasis
  have hspan : Submodule.span ℤ (Set.range B) = polarDualStdLattice n := by
    rw [polarDualStdLattice, o.coe_toBasis]
  let bZ : Basis (Fin n) ℤ (polarDualStdLattice n) :=
    (B.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hspan)
  rw [ZLattice.covolume_eq_det_mul_measureReal (polarDualStdLattice n) volume bZ B]
  have hvol : volume.real (ZSpan.fundamentalDomain B) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped B volume),
      OrthonormalBasis.coe_toBasis, o.volume_parallelepiped, ENNReal.toReal_one]
  have hfun : ((↑) ∘ bZ : Fin n → EuclideanSpace ℝ (Fin n)) = ⇑B := funext fun i ↦ by
      simp only [Function.comp_apply, bZ, Basis.map_apply, LinearEquiv.coe_ofEq_apply,
        Basis.restrictScalars_apply]
  rw [hvol, mul_one, hfun, Basis.det_self, abs_one]

/-- Every Euclidean successive minimum of `polarDualStdLattice n` equals `1`. -/
@[simp] theorem polarDualStdLattice_successiveMin {n : ℕ}
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    ZLattice.successiveMin (polarDualStdLattice n)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin n))) i = 1 := by
  let _ : DiscreteTopology (polarDualStdLattice n) := polarDualStdLattice_discreteTopology n
  have _ : IsZLattice ℝ (polarDualStdLattice n) := polarDualStdLattice_isZLattice n
  have hB := polarDualUnitBall_zero_mem_interior (EuclideanSpace ℝ (Fin n))
  have hn : 0 < finrank ℝ (EuclideanSpace ℝ (Fin n)) := i.pos
  have hn_eq : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let o := EuclideanSpace.basisFun (Fin n) ℝ
  let topIdx : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1, Nat.sub_lt hn zero_lt_one⟩
  have htop_succ : (topIdx : ℕ) + 1 = n := by
    change finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1 + 1 = n
    omega
  let idxCast : Fin ((topIdx : ℕ) + 1) → Fin n := fun j ↦ ⟨j.1, j.isLt.trans_eq htop_succ⟩
  have hli' : LinearIndependent ℝ (fun j : Fin ((topIdx : ℕ) + 1) ↦ o (idxCast j)) :=
    o.toBasis.linearIndependent.comp idxCast fun _ _ h ↦ Fin.ext (Fin.mk.inj h)
  have htop_le : ZLattice.successiveMin (polarDualStdLattice n)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin n))) topIdx ≤ 1 :=
    ZLattice.successiveMin_le (i := topIdx) zero_le_one hli'
      (fun j ↦ Submodule.subset_span ⟨idxCast j, rfl⟩)
      (fun j ↦ (polarDualUnitBall_mem_smul_iff zero_le_one).mpr (o.norm_eq_one (idxCast j)).le)
  have hle_idx : i ≤ topIdx := Fin.le_def.2 (Nat.le_sub_one_of_lt i.isLt)
  have hi_le : ZLattice.successiveMin (polarDualStdLattice n)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin n))) i ≤ 1 :=
    (ZLattice.monotone_successiveMin (polarDualStdLattice n) hB hle_idx).trans htop_le
  have htr := polarDualLattice_transference (polarDualStdLattice n) hn
  rw [polarDualLattice_stdLattice] at htr
  have hzero_ge : 1 ≤ ZLattice.successiveMin (polarDualStdLattice n)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin n))) ⟨0, hn⟩ := by
    nlinarith [ZLattice.successiveMin_nonneg (polarDualStdLattice n)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin n))) ⟨0, hn⟩]
  have hzero_idx : (⟨0, hn⟩ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ≤ i :=
    Fin.le_def.2 (Nat.zero_le _)
  exact le_antisymm hi_le
    (hzero_ge.trans (ZLattice.monotone_successiveMin (polarDualStdLattice n) hB hzero_idx))

end OrthonormalAndStdLattice

section DiagonalLatticeAndSharpness

/-- Generating vectors `(α e₀, β e₁)` of the planar diagonal lattice in `ℝ²`. -/
noncomputable def polarDualDiagVec (α β : ℝ) : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ (if i = 0 then α else β) • EuclideanSpace.basisFun (Fin 2) ℝ i

/-- Planar diagonal `ℤ`-submodule $\Lambda(\alpha, \beta) \subseteq \mathbb{R}^2$. -/
noncomputable def polarDualDiagLattice (α β : ℝ) : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range (polarDualDiagVec α β))

private theorem polarDualDiagVec_apply_zero (α β : ℝ) :
    (polarDualDiagVec α β 0) 0 = α ∧ (polarDualDiagVec α β 0) 1 = 0 := by
  simp [polarDualDiagVec, EuclideanSpace.basisFun_apply]

private theorem polarDualDiagVec_apply_one (α β : ℝ) :
    (polarDualDiagVec α β 1) 0 = 0 ∧ (polarDualDiagVec α β 1) 1 = β := by
  simp [polarDualDiagVec, EuclideanSpace.basisFun_apply]

private theorem inner_fin_two (x y : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private theorem norm_sq_fin_two (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two, sq, sq]

private theorem polarDualDiagVec_norm_zero {α : ℝ} (hα : 0 ≤ α) (β : ℝ) :
    ‖polarDualDiagVec α β 0‖ = α := by
  have h0 := polarDualDiagVec_apply_zero α β
  have hsq : ‖polarDualDiagVec α β 0‖ ^ 2 = α ^ 2 := by
    rw [norm_sq_fin_two, h0.1, h0.2]
    ring
  nlinarith [norm_nonneg (polarDualDiagVec α β 0)]

private theorem polarDualDiagVec_norm_one (α : ℝ) {β : ℝ} (hβ : 0 ≤ β) :
    ‖polarDualDiagVec α β 1‖ = β := by
  have h1 := polarDualDiagVec_apply_one α β
  have hsq : ‖polarDualDiagVec α β 1‖ ^ 2 = β ^ 2 := by
    rw [norm_sq_fin_two, h1.1, h1.2]
    ring
  nlinarith [norm_nonneg (polarDualDiagVec α β 1)]

/-- Coordinate characterization of membership in `polarDualDiagLattice α β`. -/
@[simp] theorem polarDualDiagLattice_mem_iff {α β : ℝ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ polarDualDiagLattice α β ↔
      (∃ m : ℤ, x 0 = (m : ℝ) * α) ∧ (∃ n : ℤ, x 1 = (n : ℝ) * β) := by
  have hrange :
      Set.range (polarDualDiagVec α β) = {polarDualDiagVec α β 0, polarDualDiagVec α β 1} := by
    ext z
    simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [polarDualDiagLattice, hrange, Submodule.mem_span_pair]
  have h0 := polarDualDiagVec_apply_zero α β
  have h1 := polarDualDiagVec_apply_one α β
  refine ⟨?_, ?_⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp [← Int.cast_smul_eq_zsmul ℝ, h0.1, h1.1]⟩,
      ⟨n, by simp [← Int.cast_smul_eq_zsmul ℝ, h0.2, h1.2]⟩⟩
  · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m, n, ?_⟩
    ext i
    fin_cases i
    · simp [← Int.cast_smul_eq_zsmul ℝ, h0.1, h1.1, hm]
    · simp [← Int.cast_smul_eq_zsmul ℝ, h0.2, h1.2, hn]

/-- For `α, β ≠ 0`, `polarDualDiagVec α β` forms an `ℝ`-basis of `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def polarDualDiagBasis {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Basis.ofEquivFun
    { toFun := fun x i ↦ if i = 0 then α⁻¹ * x 0 else β⁻¹ * x 1
      invFun := fun c ↦ c 0 • polarDualDiagVec α β 0 + c 1 • polarDualDiagVec α β 1
      left_inv := fun x ↦ by
        have h0 := polarDualDiagVec_apply_zero α β
        have h1 := polarDualDiagVec_apply_one α β
        ext i
        fin_cases i
        · simp [h0.1, h1.1, mul_right_comm _ _ α, inv_mul_cancel₀ hα]
        · simp [h0.2, h1.2, mul_right_comm _ _ β, inv_mul_cancel₀ hβ]
      right_inv := fun c ↦ by
        have h0 := polarDualDiagVec_apply_zero α β
        have h1 := polarDualDiagVec_apply_one α β
        funext i
        fin_cases i
        · simp [h0.1, h1.1, mul_comm (c 0) α, inv_mul_cancel_left₀ hα]
        · simp [h0.2, h1.2, mul_comm (c 1) β, inv_mul_cancel_left₀ hβ]
      map_add' := fun x y ↦ by
        funext i
        fin_cases i
        · simp [mul_add]
        · simp [mul_add]
      map_smul' := fun r x ↦ by
        funext i
        fin_cases i
        · simp [mul_left_comm]
        · simp [mul_left_comm] }

/-- Evaluating `polarDualDiagBasis hα hβ` at `j` recovers `polarDualDiagVec α β j`. -/
@[simp] theorem polarDualDiagBasis_apply {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) (j : Fin 2) :
    polarDualDiagBasis hα hβ j = polarDualDiagVec α β j := by
  have h := congrFun (Basis.coe_ofEquivFun (polarDualDiagBasis hα hβ).equivFun) j
  rw [Basis.ofEquivFun_equivFun] at h
  rw [h, polarDualDiagBasis, Basis.equivFun_ofEquivFun]
  change Pi.single (M := fun _ : Fin 2 ↦ ℝ) j 1 0 • polarDualDiagVec α β 0 +
      Pi.single (M := fun _ : Fin 2 ↦ ℝ) j 1 1 • polarDualDiagVec α β 1 = polarDualDiagVec α β j
  fin_cases j
  · simp
  · simp

/-- `polarDualDiagLattice α β` is the `ℤ`-span of `polarDualDiagBasis hα hβ`. -/
theorem polarDualDiagLattice_eq_span_basis {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    polarDualDiagLattice α β = Submodule.span ℤ (Set.range (polarDualDiagBasis hα hβ)) := by
  rw [polarDualDiagLattice]
  exact congrArg (Submodule.span ℤ)
    (congrArg Set.range (funext fun j ↦ (polarDualDiagBasis_apply hα hβ j).symm))

/-- When `α ≠ 0` and `β ≠ 0`, `polarDualDiagLattice α β` carries the discrete topology. -/
theorem polarDualDiagLattice_discreteTopology {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    DiscreteTopology (polarDualDiagLattice α β) := by
  rw [polarDualDiagLattice_eq_span_basis hα hβ]
  infer_instance

/-- When `α ≠ 0` and `β ≠ 0`, `polarDualDiagLattice α β` is a full `ℤ`-lattice in `ℝ²`. -/
theorem polarDualDiagLattice_isZLattice {α β : ℝ} (hα : α ≠ 0) (hβ : β ≠ 0) :
    @IsZLattice ℝ _ (EuclideanSpace ℝ (Fin 2)) _ _ (polarDualDiagLattice α β)
      (polarDualDiagLattice_discreteTopology hα hβ) := by
  let _ : DiscreteTopology (polarDualDiagLattice α β) := polarDualDiagLattice_discreteTopology hα hβ
  refine ⟨?_⟩
  rw [polarDualDiagLattice_eq_span_basis hα hβ]
  exact ZSpan.span_top _

/-- Explicit polar dual of a diagonal lattice: `(Λ(α, β))^∨ = Λ(α⁻¹, β⁻¹)` for `α, β > 0`. -/
@[simp] theorem polarDualLattice_diagLattice {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    polarDualLattice (polarDualDiagLattice α β) = polarDualDiagLattice α⁻¹ β⁻¹ := by
  have hα0 : α ≠ 0 := hα.ne'
  have hβ0 : β ≠ 0 := hβ.ne'
  ext y
  rw [mem_polarDualLattice_iff, polarDualDiagLattice_mem_iff]
  refine ⟨fun hy ↦ ?_, fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ x hx ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hy _ (Submodule.subset_span ⟨0, rfl⟩)
    obtain ⟨n, hn⟩ := hy _ (Submodule.subset_span ⟨1, rfl⟩)
    have h0 := polarDualDiagVec_apply_zero α β
    have h1 := polarDualDiagVec_apply_one α β
    rw [inner_fin_two, h0.1, h0.2, zero_mul, add_zero] at hm
    rw [inner_fin_two, h1.1, h1.2, zero_mul, zero_add] at hn
    exact ⟨⟨m, by rw [← hm, mul_comm α (y 0), mul_inv_cancel_right₀ hα0]⟩,
      ⟨n, by rw [← hn, mul_comm β (y 1), mul_inv_cancel_right₀ hβ0]⟩⟩
  · obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := polarDualDiagLattice_mem_iff.mp hx
    refine ⟨p * m + q * n, ?_⟩
    rw [inner_fin_two, hp, hq, hm, hn, Int.cast_add, Int.cast_mul, Int.cast_mul]
    calc
      (p : ℝ) * α * ((m : ℝ) * α⁻¹) + (q : ℝ) * β * ((n : ℝ) * β⁻¹) =
          (p : ℝ) * (m : ℝ) * (α * α⁻¹) + (q : ℝ) * (n : ℝ) * (β * β⁻¹) := by ring
      _ = (p : ℝ) * (m : ℝ) + (q : ℝ) * (n : ℝ) := by
          rw [mul_inv_cancel₀ hα0, mul_inv_cancel₀ hβ0, mul_one, mul_one]

/-- For `α, β > 0`, the covolume of `polarDualDiagLattice α β` is `α * β`. -/
@[simp] theorem polarDualDiagLattice_covolume {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ZLattice.covolume (polarDualDiagLattice α β) volume = α * β := by
  let _ : DiscreteTopology (polarDualDiagLattice α β) :=
    polarDualDiagLattice_discreteTopology hα.ne' hβ.ne'
  have _ : IsZLattice ℝ (polarDualDiagLattice α β) := polarDualDiagLattice_isZLattice hα.ne' hβ.ne'
  let o := EuclideanSpace.basisFun (Fin 2) ℝ
  let B := polarDualDiagBasis hα.ne' hβ.ne'
  let bZ : Basis (Fin 2) ℤ (polarDualDiagLattice α β) := (B.restrictScalars ℤ).map
      (LinearEquiv.ofEq _ _ (polarDualDiagLattice_eq_span_basis hα.ne' hβ.ne').symm)
  have hvol : volume.real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_def, measure_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume),
      OrthonormalBasis.coe_toBasis, o.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_det_mul_measureReal (polarDualDiagLattice α β) volume bZ o.toBasis, hvol,
    mul_one]
  have hfun : ((↑) ∘ bZ : Fin 2 → EuclideanSpace ℝ (Fin 2)) = ⇑B :=
    funext fun i ↦ by simp [bZ, Basis.map_apply, LinearEquiv.coe_ofEq_apply]
  rw [hfun]
  have h0 := polarDualDiagVec_apply_zero α β
  have h1 := polarDualDiagVec_apply_one α β
  have hM (i j : Fin 2) : o.toBasis.toMatrix B i j = polarDualDiagVec α β j i := by
    dsimp only [B]
    rw [Basis.toMatrix_apply, o.coe_toBasis_repr_apply, o.repr_apply_apply,
      polarDualDiagBasis_apply, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      map_one, one_mul]
  have hdet : o.toBasis.det B = α * β := by
    rw [Basis.det_apply, Matrix.det_fin_two, hM 0 0, hM 1 1, hM 0 1, hM 1 0, h0.1, h1.2, h1.1, h0.2]
    ring
  rw [hdet, abs_of_pos (mul_pos hα hβ)]

/-- For every `α > 0`, `polarDualDiagLattice α α⁻¹` is unimodular (`covolume = 1`). -/
theorem polarDualDiagLattice_covolume_unimodular {α : ℝ} (hα : 0 < α) :
    ZLattice.covolume (polarDualDiagLattice α α⁻¹) volume = 1 := by
  rw [polarDualDiagLattice_covolume hα (inv_pos.mpr hα), mul_inv_cancel₀ hα.ne']

/-- For `α, β > 0`, the first successive minimum of `polarDualDiagLattice α β` equals `min α β`. -/
@[simp] theorem polarDualDiagLattice_successiveMin_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ZLattice.successiveMin (polarDualDiagLattice α β)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩ = min α β := by
  let _ : DiscreteTopology (polarDualDiagLattice α β) :=
    polarDualDiagLattice_discreteTopology hα.ne' hβ.ne'
  have _ : IsZLattice ℝ (polarDualDiagLattice α β) := polarDualDiagLattice_isZLattice hα.ne' hβ.ne'
  have hB := polarDualUnitBall_zero_mem_interior (EuclideanSpace ℝ (Fin 2))
  have hn : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have hu0_norm := polarDualDiagVec_norm_zero hα.le β
  have hu1_norm := polarDualDiagVec_norm_one α hβ.le
  have hle_α : ZLattice.successiveMin (polarDualDiagLattice α β)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, hn⟩ ≤ α := by
    rw [ZLattice.successiveMin_zero_le_iff (polarDualDiagLattice α β) hB hn hα.le]
    exact ⟨polarDualDiagVec α β 0, Submodule.subset_span ⟨0, rfl⟩,
      fun h0 ↦ hα.ne' (hu0_norm.symm.trans (by rw [h0, norm_zero])),
      (polarDualUnitBall_mem_smul_iff hα.le).mpr hu0_norm.le⟩
  have hle_β : ZLattice.successiveMin (polarDualDiagLattice α β)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, hn⟩ ≤ β := by
    rw [ZLattice.successiveMin_zero_le_iff (polarDualDiagLattice α β) hB hn hβ.le]
    exact ⟨polarDualDiagVec α β 1, Submodule.subset_span ⟨1, rfl⟩,
      fun h0 ↦ hβ.ne' (hu1_norm.symm.trans (by rw [h0, norm_zero])),
      (polarDualUnitBall_mem_smul_iff hβ.le).mpr hu1_norm.le⟩
  refine le_antisymm (le_min hle_α hle_β) ?_
  obtain ⟨a, ha, haL⟩ :=
    ZLattice.exists_linearIndependent_gauge_eq_successiveMin (polarDualDiagLattice α β) hB
  let x := a ⟨0, hn⟩
  have hxL : x ∈ polarDualDiagLattice α β := (haL ⟨0, hn⟩).1
  have hx0 : x ≠ 0 := ha.ne_zero ⟨0, hn⟩
  have hx_norm : ‖x‖ = ZLattice.successiveMin (polarDualDiagLattice α β)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, hn⟩ := by
    simpa only [x, polarDualUnitBall_gauge] using (haL ⟨0, hn⟩).2
  rw [← hx_norm]
  obtain ⟨⟨m, hm⟩, ⟨n, hn_coord⟩⟩ := polarDualDiagLattice_mem_iff.mp hxL
  have hmn : m ≠ 0 ∨ n ≠ 0 := by
    by_contra! hzero
    apply hx0
    ext i
    fin_cases i
    · simp [hm, hzero.1]
    · simp [hn_coord, hzero.2]
  have hmin_nn : 0 ≤ min α β := le_min hα.le hβ.le
  have hsq_le : (min α β) ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_fin_two, hm, hn_coord]
    rcases hmn with hm0 | hn0
    · have hm1R : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      have hmsq : (1 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith [sq_abs (m : ℝ)]
      nlinarith [pow_le_pow_left₀ hmin_nn (min_le_left α β) 2, sq_nonneg ((n : ℝ) * β)]
    · have hn1R : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hnsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      nlinarith [pow_le_pow_left₀ hmin_nn (min_le_right α β) 2, sq_nonneg ((m : ℝ) * α)]
  nlinarith [norm_nonneg x]

/-- For `α, β > 0`, the second successive minimum of `polarDualDiagLattice α β` equals `max α β`. -/
@[simp] theorem polarDualDiagLattice_successiveMin_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ZLattice.successiveMin (polarDualDiagLattice α β)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨1, by simp⟩ = max α β := by
  let _ : DiscreteTopology (polarDualDiagLattice α β) :=
    polarDualDiagLattice_discreteTopology hα.ne' hβ.ne'
  have _ : IsZLattice ℝ (polarDualDiagLattice α β) := polarDualDiagLattice_isZLattice hα.ne' hβ.ne'
  let _ : DiscreteTopology (polarDualDiagLattice α⁻¹ β⁻¹) :=
    polarDualDiagLattice_discreteTopology (inv_ne_zero hα.ne') (inv_ne_zero hβ.ne')
  have _ : IsZLattice ℝ (polarDualDiagLattice α⁻¹ β⁻¹) :=
    polarDualDiagLattice_isZLattice (inv_ne_zero hα.ne') (inv_ne_zero hβ.ne')
  have hmax_pos : 0 < max α β := lt_max_of_lt_left hα
  have hupper : ZLattice.successiveMin (polarDualDiagLattice α β)
      (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨1, by simp⟩ ≤ max α β := by
    let B := polarDualDiagBasis hα.ne' hβ.ne'
    refine ZLattice.successiveMin_le hmax_pos.le B.linearIndependent ?_ ?_
    · intro j
      rw [polarDualDiagLattice_eq_span_basis hα.ne' hβ.ne']
      exact Submodule.subset_span ⟨j, rfl⟩
    · intro j
      rw [polarDualUnitBall_mem_smul_iff hmax_pos.le]
      dsimp only [B]
      rw [polarDualDiagBasis_apply]
      fin_cases j
      · change ‖polarDualDiagVec α β 0‖ ≤ max α β
        rw [polarDualDiagVec_norm_zero hα.le β]
        exact le_max_left α β
      · change ‖polarDualDiagVec α β 1‖ ≤ max α β
        rw [polarDualDiagVec_norm_one α hβ.le]
        exact le_max_right α β
  refine le_antisymm hupper ?_
  have hn : 0 < finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by simp
  have htr := polarDualLattice_transference (polarDualDiagLattice α⁻¹ β⁻¹) hn
  rw [polarDualLattice_diagLattice (inv_pos.mpr hα) (inv_pos.mpr hβ), inv_inv, inv_inv] at htr
  have hidx : (⟨finrank ℝ (EuclideanSpace ℝ (Fin 2)) - 1, Nat.sub_lt hn zero_lt_one⟩ :
      Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) = ⟨1, by simp⟩ := Fin.ext (by simp)
  rw [hidx, polarDualDiagLattice_successiveMin_zero (inv_pos.mpr hα) (inv_pos.mpr hβ)] at htr
  have hmin_inv : min α⁻¹ β⁻¹ = (max α β)⁻¹ := by
    rcases le_total α β with hle | hle
    · rw [max_eq_right hle, min_eq_right (inv_anti₀ hα hle)]
    · rw [max_eq_left hle, min_eq_left (inv_anti₀ hβ hle)]
  rw [hmin_inv] at htr
  have hmul := mul_le_mul_of_nonneg_left htr hmax_pos.le
  rwa [mul_one, ← mul_assoc, mul_inv_cancel₀ hmax_pos.ne', one_mul] at hmul

/-- Explicit planar sharpness (`0 < ε < 2`): `α = √(ε / 2)` gives `λ_1(L) * λ_1(L^∨) = α^2 < ε`. -/
theorem polarDualDiagLattice_sharpness_of_lt_two {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε < 2) :
    let α := Real.sqrt (ε / 2)
    let L := polarDualDiagLattice α α⁻¹
    0 < α ∧ α < 1 ∧ ZLattice.covolume L volume = 1 ∧
      ZLattice.successiveMin L (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩ *
        ZLattice.successiveMin (polarDualLattice L)
          (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩ = α ^ 2 ∧
      α ^ 2 < ε := by
  dsimp only
  set α := Real.sqrt (ε / 2)
  have hhalf_pos : 0 < ε / 2 := by linarith
  have hα_pos : 0 < α := Real.sqrt_pos.mpr hhalf_pos
  have hα_sq : α ^ 2 = ε / 2 := Real.sq_sqrt hhalf_pos.le
  have hα_lt_one : α < 1 := by nlinarith
  have hα_mul_le : α * α ≤ 1 := by nlinarith
  have hα_le_inv : α ≤ α⁻¹ := by calc
      α = α * (α * α⁻¹) := by rw [mul_inv_cancel₀ hα_pos.ne', mul_one]
      _ = α * α * α⁻¹ := by ring
      _ ≤ 1 * α⁻¹ := mul_le_mul_of_nonneg_right hα_mul_le (inv_pos.mpr hα_pos).le
      _ = α⁻¹ := one_mul _
  refine ⟨hα_pos, hα_lt_one, polarDualDiagLattice_covolume_unimodular hα_pos, ?_, by linarith⟩
  rw [polarDualLattice_diagLattice hα_pos (inv_pos.mpr hα_pos), inv_inv,
    polarDualDiagLattice_successiveMin_zero hα_pos (inv_pos.mpr hα_pos),
    polarDualDiagLattice_successiveMin_zero (inv_pos.mpr hα_pos) hα_pos,
    min_comm α⁻¹ α, min_eq_left hα_le_inv, sq]

/-- Unconditional dimension-2 sharpness: for every `ε > 0`, `λ_1(L) * λ_1(L^∨) < ε` is realized. -/
theorem polarDualDiagLattice_exists_sharpness {ε : ℝ} (hε : 0 < ε) : ∃ α : ℝ, 0 < α ∧ α < 1 ∧
      ZLattice.covolume (polarDualDiagLattice α α⁻¹) volume = 1 ∧
      ZLattice.successiveMin (polarDualDiagLattice α α⁻¹)
          (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩ *
        ZLattice.successiveMin (polarDualLattice (polarDualDiagLattice α α⁻¹))
          (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩ = α ^ 2 ∧
      α ^ 2 < ε := by
  set δ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_lt_two : δ < 2 := (min_le_right ε 1).trans_lt (by norm_num)
  obtain ⟨hα_pos, hα_lt, hcov, hprod, hsq_lt⟩ :=
    polarDualDiagLattice_sharpness_of_lt_two hδ_pos hδ_lt_two
  exact ⟨Real.sqrt (δ / 2), hα_pos, hα_lt, hcov, hprod, hsq_lt.trans_le (min_le_left ε 1)⟩

/-- Refutation of `1 ≤ λ_1(L) * λ_1(L^∨)` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem polarDualDiagLattice_not_forall_one_le_first_min_mul :
    ¬ (∀ (L : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) [DiscreteTopology L] [IsZLattice ℝ L],
      1 ≤ ZLattice.successiveMin L (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩ *
          ZLattice.successiveMin (polarDualLattice L)
            (polarDualUnitBall (EuclideanSpace ℝ (Fin 2))) ⟨0, by simp⟩) := by
  intro hall
  obtain ⟨α, hα_pos, _, _, hprod, hsq_lt⟩ := polarDualDiagLattice_exists_sharpness zero_lt_one
  let _ : DiscreteTopology (polarDualDiagLattice α α⁻¹) :=
    polarDualDiagLattice_discreteTopology hα_pos.ne' (inv_ne_zero hα_pos.ne')
  have _ : IsZLattice ℝ (polarDualDiagLattice α α⁻¹) :=
    polarDualDiagLattice_isZLattice hα_pos.ne' (inv_ne_zero hα_pos.ne')
  have hge := hall (polarDualDiagLattice α α⁻¹)
  linarith

end DiagonalLatticeAndSharpness

end ZLattice
