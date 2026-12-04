module

public import PaperLib.AlgebraicGeometry.Surface.ResolutionGraph
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Rational Dual Lattice, Canonical Cycle, Lipman Cone, and Jump Supports

Given a weighted dual resolution graph `G : ResolutionGraph ι` on a finite curve index type `ι`,
this module builds the rational intersection space $L \otimes \mathbb{Q} = (\iota \to \mathbb{Q})$,
the dual lattice $L' = \mathrm{Hom}_{\mathbb{Z}}(L, \mathbb{Z}) \subset L \otimes \mathbb{Q}$,
the antidual basis $\{E_i^*\}_{i \in \iota}$ satisfying $(E_i^*, E_j) = -\delta_{ij}$, the
discriminant group $H = L' / L$, the rational canonical cycle $Z_K \in L'$, the rational and dual
Lipman cones $\mathcal{S}_{\mathbb{Q}}, \mathcal{S}'$ together with Artin–Laufer closure on
$\mathcal{S}$, componentwise floor/ceiling/fractional-part operations, and the combinatorial
jumping-divisor support $D_c$ of $\lfloor Z + c F \rfloor$ on $\mathbb{R}$.

## Main declarations

* `ofCycle`, `IsIntegralCycle`, `integralLattice`, `floorCycle`, `ceilCycle`, `fractCycle`,
  `floorCycleR`, `ceilCycleR`, `fractCycleR`, `jumpSupport`.
* `ResolutionGraph.interQ`, `ResolutionGraph.interQ_symm`, `ResolutionGraph.interQ_self_neg`,
  `ResolutionGraph.eq_zero_of_forall_interQ_basisCycle_eq_zero`,
  `ResolutionGraph.det_interMatrix_ne_zero`, `ResolutionGraph.isUnit_interMatrixQ`.
* `ResolutionGraph.dualBasis`, `ResolutionGraph.dualBasis_nonneg`,
  `ResolutionGraph.dualBasis_diag_pos`, `ResolutionGraph.dualBasis_pos_of_isConnected`,
  `ResolutionGraph.interQ_dualBasis_basisCycle`, `ResolutionGraph.interQ_dualBasis_dualBasis`,
  `ResolutionGraph.eq_sum_neg_interQ_basisCycle_smul_dualBasis`,
  `ResolutionGraph.linearIndependent_dualBasis`.
* `ResolutionGraph.dualLattice`, `ResolutionGraph.integralSubgroup`,
  `ResolutionGraph.discriminantGroup`, `ResolutionGraph.det_smul_mem_integralLattice`,
  `ResolutionGraph.natAbs_det_smul_mem_integralLattice`,
  `ResolutionGraph.instFiniteDiscriminantGroup`, `ResolutionGraph.IsRationalHomologySphere`.
* `ResolutionGraph.canonicalCycle`, `ResolutionGraph.interQ_canonicalCycle_basisCycle`,
  `ResolutionGraph.canonicalCycle_mem_dualLattice`, `ResolutionGraph.cycleEulerQ`,
  `ResolutionGraph.cycleEuler_eq_interQ`,
  `ResolutionGraph.hasIntegralCanonicalCycle_iff_isIntegralCycle`,
  `ResolutionGraph.canonicalCycle_nonneg_of_isMinimal`.
* `ResolutionGraph.ratLipmanCone`, `ResolutionGraph.dualLipmanCone`, `ResolutionGraph.lipmanCone`,
  `ResolutionGraph.nonneg_of_mem_ratLipmanCone`,
  `ResolutionGraph.apply_pos_of_mem_ratLipmanCone_of_isConnected`,
  `ResolutionGraph.inf_mem_ratLipmanCone`, `ResolutionGraph.lipmanClosure`,
  `ResolutionGraph.lipmanClosure_mem_lipmanCone`, `ResolutionGraph.le_lipmanClosure`,
  `ResolutionGraph.lipmanClosure_le`, `ResolutionGraph.lipmanClosure_sup_zero`.
* `ResolutionGraph.effectiveCycleAt`, `floorCycleR_linear_mono`,
  `exists_floorCycleR_linear_eq_on_Ico`, `exists_floorCycleR_linear_sub_eq_sub_reducedCycle`,
  `finite_jumpPoints_Icc`, `jumpSupport_add_one`.
* `ResolutionGraph.blowupOriginGraph`, `ResolutionGraph.exists_dualLattice_nonvacuity_witnesses`.
-/

@[expose] public section

open scoped Matrix

namespace AlgebraicGeometry

section RationalCyclesAndRounding
variable {ι : Type*}

/-- Canonical rational embedding `L → L ⊗ ℚ` sending an integral cycle `D : ι → ℤ` to
`fun i ↦ (D i : ℚ)`. -/
def ofCycle (D : ExceptionalCycle ι) : ι → ℚ := fun i ↦ (D i : ℚ)

theorem ofCycle_def (D : ExceptionalCycle ι) : ofCycle D = fun i ↦ (D i : ℚ) := rfl

@[simp, grind =] theorem ofCycle_apply (D : ExceptionalCycle ι) (i : ι) :
    ofCycle D i = (D i : ℚ) := rfl

@[simp] theorem ofCycle_zero : ofCycle (0 : ExceptionalCycle ι) = 0 := rfl

@[simp] theorem ofCycle_add (C D : ExceptionalCycle ι) :
    ofCycle (C + D) = ofCycle C + ofCycle D := by ext i; simp

@[simp] theorem ofCycle_sub (C D : ExceptionalCycle ι) :
    ofCycle (C - D) = ofCycle C - ofCycle D := by ext i; simp

@[simp] theorem ofCycle_neg (D : ExceptionalCycle ι) :
    ofCycle (-D) = -ofCycle D := by ext i; simp

theorem ofCycle_smul (n : ℤ) (D : ExceptionalCycle ι) :
    ofCycle (n • D) = (n : ℚ) • ofCycle D := by ext i; simp

theorem ofCycle_basisCycle [DecidableEq ι] (i : ι) :
    ofCycle (basisCycle i) = Pi.single i (1 : ℚ) := by
  ext j; by_cases h : j = i <;> simp [h]

theorem ofCycle_injective : Function.Injective (ofCycle : ExceptionalCycle ι → (ι → ℚ)) :=
  fun _ _ h ↦ funext fun i ↦ Int.cast_injective (congrFun h i)

@[simp] theorem ofCycle_inj {C D : ExceptionalCycle ι} : ofCycle C = ofCycle D ↔ C = D :=
  ofCycle_injective.eq_iff

@[simp] theorem ofCycle_le_iff {C D : ExceptionalCycle ι} : ofCycle C ≤ ofCycle D ↔ C ≤ D :=
  forall_congr' fun _ ↦ Int.cast_le

@[simp] theorem ofCycle_nonneg_iff {D : ExceptionalCycle ι} : 0 ≤ ofCycle D ↔ 0 ≤ D :=
  ofCycle_le_iff (C := 0)

/-- The additive homomorphism `ExceptionalCycle ι →+ (ι → ℚ)` induced by `ofCycle`. -/
def ofCycleHom (ι : Type*) : ExceptionalCycle ι →+ (ι → ℚ) where
  toFun := ofCycle
  map_zero' := ofCycle_zero
  map_add' := ofCycle_add

@[simp] theorem ofCycleHom_apply (D : ExceptionalCycle ι) : ofCycleHom ι D = ofCycle D := rfl

/-- A rational cycle `x : ι → ℚ` is **integral** if every coordinate `x i` is an integer. -/
def IsIntegralCycle (x : ι → ℚ) : Prop := ∀ i : ι, ∃ n : ℤ, x i = n

theorem isIntegralCycle_def (x : ι → ℚ) : IsIntegralCycle x = ∀ i : ι, ∃ n : ℤ, x i = n := rfl

@[simp, grind =] theorem isIntegralCycle_iff {x : ι → ℚ} :
    IsIntegralCycle x ↔ ∀ i : ι, ∃ n : ℤ, x i = n := Iff.rfl

theorem isIntegralCycle_iff_exists_ofCycle {x : ι → ℚ} :
    IsIntegralCycle x ↔ ∃ D : ExceptionalCycle ι, ofCycle D = x := by
  refine ⟨fun h ↦ ⟨fun i ↦ (h i).choose, funext fun i ↦ (h i).choose_spec.symm⟩, ?_⟩
  rintro ⟨D, rfl⟩ i; exact ⟨D i, rfl⟩

theorem isIntegralCycle_ofCycle (D : ExceptionalCycle ι) : IsIntegralCycle (ofCycle D) :=
  fun i ↦ ⟨D i, rfl⟩

theorem isIntegralCycle_zero : IsIntegralCycle (0 : ι → ℚ) := fun _ ↦ ⟨0, by simp⟩

theorem IsIntegralCycle.add {x y : ι → ℚ} (hx : IsIntegralCycle x) (hy : IsIntegralCycle y) :
    IsIntegralCycle (x + y) := fun i ↦ by
  obtain ⟨m, hm⟩ := hx i; obtain ⟨n, hn⟩ := hy i; exact ⟨m + n, by simp [hm, hn]⟩

theorem IsIntegralCycle.neg {x : ι → ℚ} (hx : IsIntegralCycle x) : IsIntegralCycle (-x) :=
  fun i ↦ by obtain ⟨n, hn⟩ := hx i; exact ⟨-n, by simp [hn]⟩

theorem IsIntegralCycle.sub {x y : ι → ℚ} (hx : IsIntegralCycle x) (hy : IsIntegralCycle y) :
    IsIntegralCycle (x - y) := by rw [sub_eq_add_neg]; exact hx.add hy.neg

theorem IsIntegralCycle.zsmul {x : ι → ℚ} (n : ℤ) (hx : IsIntegralCycle x) :
    IsIntegralCycle (n • x) := fun i ↦ by
  obtain ⟨m, hm⟩ := hx i; exact ⟨n * m, by simp [hm]⟩

/-- The integral lattice `L` viewed as an additive subgroup of `ι → ℚ`. -/
def integralLattice (ι : Type*) : AddSubgroup (ι → ℚ) where
  carrier := {x | IsIntegralCycle x}
  zero_mem' := isIntegralCycle_zero
  add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg

@[simp, grind =] theorem mem_integralLattice {x : ι → ℚ} :
    x ∈ integralLattice ι ↔ IsIntegralCycle x := Iff.rfl

theorem ofCycle_mem_integralLattice (D : ExceptionalCycle ι) : ofCycle D ∈ integralLattice ι :=
  isIntegralCycle_ofCycle D

/-- Componentwise floor `⌊x⌋` of a rational cycle `x : ι → ℚ`. -/
def floorCycle (x : ι → ℚ) : ExceptionalCycle ι := fun i ↦ ⌊x i⌋

theorem floorCycle_def (x : ι → ℚ) : floorCycle x = fun i ↦ ⌊x i⌋ := rfl

@[simp, grind =] theorem floorCycle_apply (x : ι → ℚ) (i : ι) : floorCycle x i = ⌊x i⌋ := rfl

/-- Componentwise ceiling `⌈x⌉` of a rational cycle `x : ι → ℚ`. -/
def ceilCycle (x : ι → ℚ) : ExceptionalCycle ι := fun i ↦ ⌈x i⌉

theorem ceilCycle_def (x : ι → ℚ) : ceilCycle x = fun i ↦ ⌈x i⌉ := rfl

@[simp, grind =] theorem ceilCycle_apply (x : ι → ℚ) (i : ι) : ceilCycle x i = ⌈x i⌉ := rfl

/-- Componentwise fractional part `{x}` of a rational cycle `x : ι → ℚ`. -/
def fractCycle (x : ι → ℚ) : ι → ℚ := fun i ↦ Int.fract (x i)

theorem fractCycle_def (x : ι → ℚ) : fractCycle x = fun i ↦ Int.fract (x i) := rfl

@[simp, grind =] theorem fractCycle_apply (x : ι → ℚ) (i : ι) :
    fractCycle x i = Int.fract (x i) := rfl

@[simp] theorem floorCycle_ofCycle (D : ExceptionalCycle ι) : floorCycle (ofCycle D) = D := by
  ext i; simp

@[simp] theorem ceilCycle_ofCycle (D : ExceptionalCycle ι) : ceilCycle (ofCycle D) = D := by
  ext i; simp

@[simp] theorem fractCycle_ofCycle (D : ExceptionalCycle ι) : fractCycle (ofCycle D) = 0 := by
  ext i; simp

theorem ofCycle_floorCycle_add_fractCycle (x : ι → ℚ) :
    ofCycle (floorCycle x) + fractCycle x = x := by
  ext i; simp [Int.floor_add_fract]

theorem floorCycle_add_ofCycle (x : ι → ℚ) (D : ExceptionalCycle ι) :
    floorCycle (x + ofCycle D) = floorCycle x + D := by
  ext i; simp [Int.floor_add_intCast]

theorem ceilCycle_add_ofCycle (x : ι → ℚ) (D : ExceptionalCycle ι) :
    ceilCycle (x + ofCycle D) = ceilCycle x + D := by
  ext i; simp [Int.ceil_add_intCast]

theorem fractCycle_add_ofCycle (x : ι → ℚ) (D : ExceptionalCycle ι) :
    fractCycle (x + ofCycle D) = fractCycle x := by
  ext i; simp [Int.fract_add_intCast]

theorem neg_floorCycle (x : ι → ℚ) : -floorCycle x = ceilCycle (-x) := by
  ext i; simp [Int.ceil_neg]

theorem neg_ceilCycle (x : ι → ℚ) : -ceilCycle x = floorCycle (-x) := by
  ext i; simp [Int.floor_neg]

theorem fractCycle_nonneg (x : ι → ℚ) : 0 ≤ fractCycle x := fun i ↦ Int.fract_nonneg (x i)

theorem fractCycle_lt_one (x : ι → ℚ) (i : ι) : fractCycle x i < 1 := Int.fract_lt_one (x i)

theorem floorCycle_mono {x y : ι → ℚ} (hxy : x ≤ y) : floorCycle x ≤ floorCycle y :=
  fun i ↦ Int.floor_mono (hxy i)

theorem ceilCycle_mono {x y : ι → ℚ} (hxy : x ≤ y) : ceilCycle x ≤ ceilCycle y :=
  fun i ↦ Int.ceil_mono (hxy i)

theorem le_floorCycle_iff {D : ExceptionalCycle ι} {x : ι → ℚ} :
    D ≤ floorCycle x ↔ ofCycle D ≤ x :=
  forall_congr' fun _ ↦ Int.le_floor

theorem ceilCycle_le_iff {x : ι → ℚ} {D : ExceptionalCycle ι} :
    ceilCycle x ≤ D ↔ x ≤ ofCycle D :=
  forall_congr' fun _ ↦ Int.ceil_le

theorem ofCycle_floorCycle_le (x : ι → ℚ) : ofCycle (floorCycle x) ≤ x :=
  fun i ↦ Int.floor_le (x i)

theorem le_ofCycle_ceilCycle (x : ι → ℚ) : x ≤ ofCycle (ceilCycle x) :=
  fun i ↦ Int.le_ceil (x i)

theorem floorCycle_le_of_le {x : ι → ℚ} {D : ExceptionalCycle ι} (hx : x ≤ ofCycle D) :
    floorCycle x ≤ D := fun i ↦
  Int.floor_le_iff.mpr (lt_of_le_of_lt (hx i) (by simp only [ofCycle_apply]; linarith))

/-- Componentwise floor `⌊x⌋` of a real cycle `x : ι → ℝ`. -/
noncomputable def floorCycleR (x : ι → ℝ) : ExceptionalCycle ι := fun i ↦ ⌊x i⌋

theorem floorCycleR_def (x : ι → ℝ) : floorCycleR x = fun i ↦ ⌊x i⌋ := rfl

@[simp, grind =] theorem floorCycleR_apply (x : ι → ℝ) (i : ι) : floorCycleR x i = ⌊x i⌋ := rfl

/-- Componentwise ceiling `⌈x⌉` of a real cycle `x : ι → ℝ`. -/
noncomputable def ceilCycleR (x : ι → ℝ) : ExceptionalCycle ι := fun i ↦ ⌈x i⌉

theorem ceilCycleR_def (x : ι → ℝ) : ceilCycleR x = fun i ↦ ⌈x i⌉ := rfl

@[simp, grind =] theorem ceilCycleR_apply (x : ι → ℝ) (i : ι) : ceilCycleR x i = ⌈x i⌉ := rfl

/-- Componentwise fractional part `{x}` of a real cycle `x : ι → ℝ`. -/
noncomputable def fractCycleR (x : ι → ℝ) : ι → ℝ := fun i ↦ Int.fract (x i)

theorem fractCycleR_def (x : ι → ℝ) : fractCycleR x = fun i ↦ Int.fract (x i) := rfl

@[simp, grind =] theorem fractCycleR_apply (x : ι → ℝ) (i : ι) :
    fractCycleR x i = Int.fract (x i) := rfl

theorem neg_floorCycleR (x : ι → ℝ) : -floorCycleR x = ceilCycleR (-x) := by
  ext i; simp [Int.ceil_neg]

theorem neg_ceilCycleR (x : ι → ℝ) : -ceilCycleR x = floorCycleR (-x) := by
  ext i; simp [Int.floor_neg]

@[simp] theorem floorCycleR_ratCast (x : ι → ℚ) :
    floorCycleR (fun i ↦ (x i : ℝ)) = floorCycle x := by
  ext i; simp

@[simp] theorem ceilCycleR_ratCast (x : ι → ℚ) :
    ceilCycleR (fun i ↦ (x i : ℝ)) = ceilCycle x := by
  ext i; simp

theorem floorCycleR_mono {x y : ι → ℝ} (hxy : x ≤ y) : floorCycleR x ≤ floorCycleR y :=
  fun i ↦ Int.floor_mono (hxy i)

theorem ceilCycleR_mono {x y : ι → ℝ} (hxy : x ≤ y) : ceilCycleR x ≤ ceilCycleR y :=
  fun i ↦ Int.ceil_mono (hxy i)

theorem floorCycleR_add_ofCycle (x : ι → ℝ) (D : ExceptionalCycle ι) :
    floorCycleR (fun i ↦ x i + (D i : ℝ)) = floorCycleR x + D := by
  ext i; simp [Int.floor_add_intCast]

/-- Support of the jumping divisor `D_c = ⌊Z + c F⌋ - ⌊Z + (c - ε) F⌋`: those vertices `i : ι`
where `c * F i + Z i` is an integer. -/
noncomputable def jumpSupport [Fintype ι] (c : ℝ) (F Z : ι → ℚ) : Finset ι := by
  classical
  exact Finset.univ.filter (fun i ↦ ∃ k : ℤ, c * (F i : ℝ) + (Z i : ℝ) = k)

theorem jumpSupport_def [Fintype ι] (c : ℝ) (F Z : ι → ℚ) :
    jumpSupport c F Z =
      @Finset.filter ι (fun i ↦ ∃ k : ℤ, c * (F i : ℝ) + (Z i : ℝ) = k)
        (Classical.decPred _) Finset.univ := rfl

@[simp, grind =] theorem mem_jumpSupport [Fintype ι] {c : ℝ} {F Z : ι → ℚ} {i : ι} :
    i ∈ jumpSupport c F Z ↔ ∃ k : ℤ, c * (F i : ℝ) + (Z i : ℝ) = k := by
  simp [jumpSupport]

end RationalCyclesAndRounding

namespace ResolutionGraph

section RationalPairingAndDualBasis
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma det_map_intCast (M : Matrix ι ι ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).det = (M.det : ℚ) :=
  ((Int.castRingHom ℚ).map_det M).symm

private lemma adjugate_map_intCast (M : Matrix ι ι ℤ) :
    (M.map (Int.cast : ℤ → ℚ)).adjugate = M.adjugate.map (Int.cast : ℤ → ℚ) :=
  ((Int.castRingHom ℚ).map_adjugate M).symm

/-- Rational **intersection pairing** `(x, y) = ∑ i, ∑ j, x i * G.interMatrix i j * y j`
on `L ⊗ ℚ = (ι → ℚ)`. -/
def interQ (G : ResolutionGraph ι) (x y : ι → ℚ) : ℚ :=
  ∑ i : ι, ∑ j : ι, x i * (G.interMatrix i j : ℚ) * y j

theorem interQ_def (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.interQ x y = ∑ i : ι, ∑ j : ι, x i * (G.interMatrix i j : ℚ) * y j := rfl

/-- Symmetry of the rational intersection pairing. -/
theorem interQ_symm (G : ResolutionGraph ι) (x y : ι → ℚ) : G.interQ x y = G.interQ y x := by
  simp only [interQ_def]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
    rw [G.interMatrix_isSymm.apply i j]; ring

@[simp] theorem interQ_zero_left (G : ResolutionGraph ι) (y : ι → ℚ) : G.interQ 0 y = 0 := by
  simp [interQ_def]

@[simp] theorem interQ_zero_right (G : ResolutionGraph ι) (x : ι → ℚ) : G.interQ x 0 = 0 := by
  simp [interQ_def]

theorem interQ_add_left (G : ResolutionGraph ι) (x₁ x₂ y : ι → ℚ) :
    G.interQ (x₁ + x₂) y = G.interQ x₁ y + G.interQ x₂ y := by
  simp only [interQ_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem interQ_add_right (G : ResolutionGraph ι) (x y₁ y₂ : ι → ℚ) :
    G.interQ x (y₁ + y₂) = G.interQ x y₁ + G.interQ x y₂ := by
  rw [G.interQ_symm, G.interQ_add_left, G.interQ_symm y₁ x, G.interQ_symm y₂ x]

theorem interQ_neg_left (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.interQ (-x) y = -G.interQ x y := by
  simp only [interQ_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem interQ_neg_right (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.interQ x (-y) = -G.interQ x y := by
  rw [G.interQ_symm, G.interQ_neg_left, G.interQ_symm]

theorem interQ_sub_left (G : ResolutionGraph ι) (x₁ x₂ y : ι → ℚ) :
    G.interQ (x₁ - x₂) y = G.interQ x₁ y - G.interQ x₂ y := by
  rw [sub_eq_add_neg, G.interQ_add_left, G.interQ_neg_left, sub_eq_add_neg]

theorem interQ_sub_right (G : ResolutionGraph ι) (x y₁ y₂ : ι → ℚ) :
    G.interQ x (y₁ - y₂) = G.interQ x y₁ - G.interQ x y₂ := by
  rw [sub_eq_add_neg, G.interQ_add_right, G.interQ_neg_right, sub_eq_add_neg]

theorem interQ_smul_left (G : ResolutionGraph ι) (c : ℚ) (x y : ι → ℚ) :
    G.interQ (c • x) y = c * G.interQ x y := by
  simp only [interQ_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem interQ_smul_right (G : ResolutionGraph ι) (c : ℚ) (x y : ι → ℚ) :
    G.interQ x (c • y) = c * G.interQ x y := by
  rw [G.interQ_symm, G.interQ_smul_left, G.interQ_symm]

theorem interQ_sum_left {α : Type*} (G : ResolutionGraph ι) (s : Finset α) (f : α → ι → ℚ)
    (y : ι → ℚ) : G.interQ (∑ a ∈ s, f a) y = ∑ a ∈ s, G.interQ (f a) y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, G.interQ_add_left, ih, Finset.sum_insert ha]

theorem interQ_sum_right {α : Type*} (G : ResolutionGraph ι) (x : ι → ℚ) (s : Finset α)
    (f : α → ι → ℚ) : G.interQ x (∑ a ∈ s, f a) = ∑ a ∈ s, G.interQ x (f a) := by
  rw [G.interQ_symm, G.interQ_sum_left]; exact Finset.sum_congr rfl fun _ _ ↦ G.interQ_symm _ _

@[simp] theorem interQ_ofCycle (G : ResolutionGraph ι) (C D : ExceptionalCycle ι) :
    G.interQ (ofCycle C) (ofCycle D) = (G.inter C D : ℚ) := by
  simp [interQ_def, inter_def]

theorem interQ_basisCycle_right (G : ResolutionGraph ι) (x : ι → ℚ) (j : ι) :
    G.interQ x (ofCycle (basisCycle j)) = ∑ i : ι, x i * (G.interMatrix i j : ℚ) := by
  simp [interQ_def, ofCycle_basisCycle, Pi.single_apply]

theorem interQ_basisCycle_basisCycle (G : ResolutionGraph ι) (i j : ι) :
    G.interQ (ofCycle (basisCycle i)) (ofCycle (basisCycle j)) = (G.interMatrix i j : ℚ) := by
  simp

theorem interQ_eq_sum_interQ_basisCycle (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.interQ x y = ∑ j : ι, y j * G.interQ x (ofCycle (basisCycle j)) := by
  simp_rw [interQ_basisCycle_right, Finset.mul_sum]; rw [interQ_def, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem interQ_eq_neg_dotProduct_mulVec (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.interQ x y = -(x ⬝ᵥ (-G.interMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ y) := by
  simp only [interQ_def, dotProduct, Matrix.mulVec, Matrix.neg_apply, Matrix.map_apply]
  rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Strict negative definiteness of `G.interQ`: `G.interQ x x < 0` for every `x ≠ 0`. -/
theorem interQ_self_neg (G : ResolutionGraph ι) {x : ι → ℚ} (hx : x ≠ 0) :
    G.interQ x x < 0 := by
  rw [G.interQ_eq_neg_dotProduct_mulVec]
  exact neg_lt_zero.mpr (G.isStieltjes_neg_interMatrix.dotProduct_mulVec_pos hx)

theorem interQ_self_nonpos (G : ResolutionGraph ι) (x : ι → ℚ) : G.interQ x x ≤ 0 := by
  rcases eq_or_ne x 0 with rfl | hne; · simp
  · exact (G.interQ_self_neg hne).le

@[simp] theorem interQ_self_eq_zero_iff (G : ResolutionGraph ι) (x : ι → ℚ) :
    G.interQ x x = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ by by_contra hne; exact (G.interQ_self_neg hne).ne h0, fun h0 ↦ by subst h0; simp⟩

/-- Nondegeneracy of `G.interQ`: if `x` pairs to `0` against every basis cycle, then `x = 0`. -/
theorem eq_zero_of_forall_interQ_basisCycle_eq_zero (G : ResolutionGraph ι) {x : ι → ℚ}
    (h : ∀ j : ι, G.interQ x (ofCycle (basisCycle j)) = 0) : x = 0 :=
  (G.interQ_self_eq_zero_iff x).mp (by rw [G.interQ_eq_sum_interQ_basisCycle]; simp [h])

theorem eq_of_forall_interQ_basisCycle_eq (G : ResolutionGraph ι) {x y : ι → ℚ}
    (h : ∀ j : ι, G.interQ x (ofCycle (basisCycle j)) = G.interQ y (ofCycle (basisCycle j))) :
    x = y :=
  sub_eq_zero.mp (G.eq_zero_of_forall_interQ_basisCycle_eq_zero fun j ↦ by
    rw [G.interQ_sub_left, h j, sub_self])

/-- The rationalized intersection matrix `G.interMatrix.map (Int.cast : ℤ → ℚ)` is a unit. -/
theorem isUnit_interMatrixQ (G : ResolutionGraph ι) :
    IsUnit (G.interMatrix.map (Int.cast : ℤ → ℚ)) := by
  have hneg := G.isStieltjes_neg_interMatrix.isUnit
  simpa using hneg.neg

/-- The integral intersection matrix `G.interMatrix` has nonzero determinant. -/
theorem det_interMatrix_ne_zero (G : ResolutionGraph ι) : G.interMatrix.det ≠ 0 := by
  intro h0
  have hq : (G.interMatrix.map (Int.cast : ℤ → ℚ)).det = 0 := by
    rw [det_map_intCast, h0, Int.cast_zero]
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp G.isUnit_interMatrixQ
  exact hunit.ne_zero hq

/-- The **antidual basis element** `E_i^* ∈ L ⊗ ℚ`, defined as the unique rational cycle
satisfying `(E_i^*, E_j) = -δ_{ij}`. -/
noncomputable def dualBasis (G : ResolutionGraph ι) (i : ι) : ι → ℚ :=
  (-G.interMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Pi.single i (1 : ℚ)

theorem dualBasis_def (G : ResolutionGraph ι) (i : ι) :
    G.dualBasis i = (-G.interMatrix.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ Pi.single i (1 : ℚ) := rfl

theorem dualBasis_apply (G : ResolutionGraph ι) (i j : ι) :
    G.dualBasis i j = (-G.interMatrix.map (Int.cast : ℤ → ℚ))⁻¹ j i := by
  simp [dualBasis_def, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem dualBasis_symm (G : ResolutionGraph ι) (i j : ι) :
    G.dualBasis i j = G.dualBasis j i := by
  rw [G.dualBasis_apply i j, G.dualBasis_apply j i,
    G.isStieltjes_neg_interMatrix.isSymm_inv.apply j i]

/-- Every antidual basis vector has nonnegative coordinates (`0 ≤ E_i^* j`). -/
theorem dualBasis_nonneg (G : ResolutionGraph ι) (i j : ι) : 0 ≤ G.dualBasis i j := by
  rw [G.dualBasis_apply]; exact G.isStieltjes_neg_interMatrix.inv_apply_nonneg j i

/-- The diagonal coordinate `E_i^* i` is strictly positive. -/
theorem dualBasis_diag_pos (G : ResolutionGraph ι) (i : ι) : 0 < G.dualBasis i i := by
  rw [G.dualBasis_apply]; exact G.isStieltjes_neg_interMatrix.inv_diag_pos i

theorem dualBasis_pos (G : ResolutionGraph ι) (i : ι) : 0 < G.dualBasis i :=
  lt_of_le_of_ne (fun j ↦ G.dualBasis_nonneg i j) fun h0 ↦
    (G.dualBasis_diag_pos i).ne' (congrFun h0 i).symm

private theorem neg_interMatrixQ_mulVec_dualBasis (G : ResolutionGraph ι) (i : ι) :
    (-G.interMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ G.dualBasis i = Pi.single i (1 : ℚ) := by
  have hunit := (Matrix.isUnit_iff_isUnit_det _).mp G.isStieltjes_neg_interMatrix.isUnit
  rw [dualBasis_def, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]

/-- Dual-basis characterization `(E_i^*, E_j) = -δ_{ij}`. -/
@[simp, grind =] theorem interQ_dualBasis_basisCycle (G : ResolutionGraph ι) (i j : ι) :
    G.interQ (G.dualBasis i) (ofCycle (basisCycle j)) = if j = i then -1 else 0 := by
  rw [G.interQ_eq_neg_dotProduct_mulVec,
    G.isStieltjes_neg_interMatrix.isSymm.dotProduct_mulVec_comm,
    G.neg_interMatrixQ_mulVec_dualBasis i, ofCycle_basisCycle]
  simp only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hji : j = i <;> simp [hji, eq_comm]

@[simp] theorem interQ_basisCycle_dualBasis (G : ResolutionGraph ι) (i j : ι) :
    G.interQ (ofCycle (basisCycle j)) (G.dualBasis i) = if j = i then -1 else 0 := by
  rw [G.interQ_symm, G.interQ_dualBasis_basisCycle]

/-- Pairing of two antidual basis elements: `(E_i^*, E_j^*) = - E_i^* j`. -/
@[simp] theorem interQ_dualBasis_dualBasis (G : ResolutionGraph ι) (i j : ι) :
    G.interQ (G.dualBasis i) (G.dualBasis j) = -G.dualBasis i j := by
  rw [G.interQ_eq_neg_dotProduct_mulVec,
    G.isStieltjes_neg_interMatrix.isSymm.dotProduct_mulVec_comm,
    G.neg_interMatrixQ_mulVec_dualBasis i]
  simp [dotProduct, Pi.single_apply, G.dualBasis_symm i j]

/-- Coordinate expansion of any `x : ι → ℚ` in the antidual basis `{E_i^*}`. -/
theorem eq_sum_neg_interQ_basisCycle_smul_dualBasis (G : ResolutionGraph ι) (x : ι → ℚ) :
    x = ∑ i : ι, (-G.interQ x (ofCycle (basisCycle i))) • G.dualBasis i := by
  refine G.eq_of_forall_interQ_basisCycle_eq fun j ↦ ?_
  rw [G.interQ_sum_left]
  simp only [G.interQ_smul_left, G.interQ_dualBasis_basisCycle, mul_ite, mul_neg, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_neg]

theorem interQ_right_dualBasis (G : ResolutionGraph ι) (x : ι → ℚ) (i : ι) :
    G.interQ x (G.dualBasis i) = -x i := by
  have hx : x = ∑ j : ι, x j • ofCycle (basisCycle j) := by
    ext k; simp [Finset.sum_apply, ofCycle_basisCycle, Pi.single_apply]
  conv_lhs => rw [hx, G.interQ_sum_left]
  simp [G.interQ_smul_left]

/-- Linear independence of the antidual basis `{E_i^*}` over `ℚ`. -/
theorem linearIndependent_dualBasis (G : ResolutionGraph ι) :
    LinearIndependent ℚ G.dualBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hpair := congrArg (fun v ↦ G.interQ v (ofCycle (basisCycle j))) hc
  rw [G.interQ_sum_left, G.interQ_zero_left] at hpair
  simp only [G.interQ_smul_left, G.interQ_dualBasis_basisCycle, mul_ite, mul_neg, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_eq_zero] at hpair
  exact hpair

end RationalPairingAndDualBasis

section DualLatticeAndDiscriminant
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **dual lattice** `L' = Hom_ℤ(L, ℤ) ⊂ L ⊗ ℚ`, consisting of rational cycles `x : ι → ℚ`
whose intersection pairing against every basis cycle `E_j` is an integer. -/
def dualLattice (G : ResolutionGraph ι) : AddSubgroup (ι → ℚ) where
  carrier := {x : ι → ℚ | ∀ j : ι, ∃ n : ℤ, G.interQ x (ofCycle (basisCycle j)) = n}
  zero_mem' j := ⟨0, by simp⟩
  add_mem' hx hy j := by
    obtain ⟨m, hm⟩ := hx j; obtain ⟨n, hn⟩ := hy j
    exact ⟨m + n, by rw [G.interQ_add_left, hm, hn, Int.cast_add]⟩
  neg_mem' hx j := by
    obtain ⟨n, hn⟩ := hx j; exact ⟨-n, by rw [G.interQ_neg_left, hn, Int.cast_neg]⟩

@[simp, grind =] theorem mem_dualLattice (G : ResolutionGraph ι) {x : ι → ℚ} :
    x ∈ G.dualLattice ↔ ∀ j : ι, ∃ n : ℤ, G.interQ x (ofCycle (basisCycle j)) = n := Iff.rfl

theorem dualBasis_mem_dualLattice (G : ResolutionGraph ι) (i : ι) :
    G.dualBasis i ∈ G.dualLattice := fun j ↦ by
  by_cases hji : j = i
  · exact ⟨-1, by simp [hji]⟩
  · exact ⟨0, by simp [hji]⟩

theorem ofCycle_mem_dualLattice (G : ResolutionGraph ι) (D : ExceptionalCycle ι) :
    ofCycle D ∈ G.dualLattice := fun j ↦ ⟨G.inter D (basisCycle j), by simp⟩

theorem integralLattice_le_dualLattice (G : ResolutionGraph ι) :
    integralLattice ι ≤ G.dualLattice := fun _ hx ↦ by
  obtain ⟨D, rfl⟩ := isIntegralCycle_iff_exists_ofCycle.mp hx
  exact G.ofCycle_mem_dualLattice D

/-- Characterization of `L'` as `ℤ`-linear combinations of the antidual basis `{E_i^*}`. -/
theorem mem_dualLattice_iff_exists_int_sum (G : ResolutionGraph ι) {x : ι → ℚ} :
    x ∈ G.dualLattice ↔ ∃ a : ι → ℤ, x = ∑ i : ι, (a i : ℚ) • G.dualBasis i := by
  refine ⟨fun hx ↦ ?_, ?_⟩
  · refine ⟨fun i ↦ -(hx i).choose, ?_⟩
    conv_lhs => rw [G.eq_sum_neg_interQ_basisCycle_smul_dualBasis x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [(hx i).choose_spec, Int.cast_neg]
  · rintro ⟨a, rfl⟩
    exact G.dualLattice.sum_mem fun i _ ↦ G.dualLattice.zsmul_mem (G.dualBasis_mem_dualLattice i) _

/-- The `ℤ`-module basis isomorphism `G.dualLattice ≃+ (ι → ℤ)` sending `x ∈ L'` to its
coordinates `(-(x, E_i))_{i ∈ ι}` in the antidual basis `{E_i^*}`. -/
noncomputable def dualLatticeEquiv (G : ResolutionGraph ι) : G.dualLattice ≃+ (ι → ℤ) where
  toFun x i := -⌊G.interQ x.1 (ofCycle (basisCycle i))⌋
  invFun a := ⟨∑ i : ι, (a i : ℚ) • G.dualBasis i,
    (G.mem_dualLattice_iff_exists_int_sum).mpr ⟨a, rfl⟩⟩
  left_inv x := by
    ext j
    have hcoeff : ∀ i : ι, (-⌊G.interQ x.1 (ofCycle (basisCycle i))⌋ : ℚ) =
        -G.interQ x.1 (ofCycle (basisCycle i)) := fun i ↦ by
      obtain ⟨n, hn⟩ := x.2 i; rw [hn, Int.floor_intCast]
    have hsum : (∑ i : ι, (-⌊G.interQ x.1 (ofCycle (basisCycle i))⌋ : ℚ) • G.dualBasis i) =
        x.1 := by
      conv_rhs => rw [G.eq_sum_neg_interQ_basisCycle_smul_dualBasis x.1]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hcoeff i]
    exact congrFun hsum j
  right_inv a := by
    ext j
    simp only [G.interQ_sum_left, G.interQ_smul_left, G.interQ_dualBasis_basisCycle, mul_ite,
      mul_neg, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [← Int.cast_neg, Int.floor_intCast, neg_neg]
  map_add' x y := by
    ext i
    obtain ⟨m, hm⟩ := x.2 i; obtain ⟨n, hn⟩ := y.2 i
    change -⌊G.interQ (x.1 + y.1) (ofCycle (basisCycle i))⌋ =
      -⌊G.interQ x.1 (ofCycle (basisCycle i))⌋ + -⌊G.interQ y.1 (ofCycle (basisCycle i))⌋
    rw [G.interQ_add_left, hm, hn, ← Int.cast_add, Int.floor_intCast, Int.floor_intCast,
      Int.floor_intCast]
    omega

/-- Multiplying any element of `L'` by `det(G.interMatrix)` yields an integral cycle in `L`. -/
theorem det_smul_mem_integralLattice (G : ResolutionGraph ι) {x : ι → ℚ} (hx : x ∈ G.dualLattice) :
    (G.interMatrix.det : ℚ) • x ∈ integralLattice ι := by
  let a : ι → ℤ := fun j ↦ (hx j).choose
  have ha : ∀ j : ι, G.interQ x (ofCycle (basisCycle j)) = (a j : ℚ) := fun j ↦ (hx j).choose_spec
  have hmul : (G.interMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ x = ofCycle a := by
    ext j
    rw [Matrix.mulVec, dotProduct]
    have hsym : (∑ i : ι, (G.interMatrix.map (Int.cast : ℤ → ℚ)) j i * x i) =
        G.interQ x (ofCycle (basisCycle j)) := by
      rw [G.interQ_basisCycle_right]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp [G.interMatrix_isSymm.apply j i, mul_comm]
    rw [hsym, ha j, ofCycle_apply]
  have hadj : (G.interMatrix.det : ℚ) • x = ofCycle (G.interMatrix.adjugate *ᵥ a) := by
    let Q := G.interMatrix.map (Int.cast : ℤ → ℚ)
    have hq_adj : Q.adjugate *ᵥ (Q *ᵥ x) = Q.det • x := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hq_det : Q.det = (G.interMatrix.det : ℚ) := det_map_intCast G.interMatrix
    have hq_adj_map : Q.adjugate = G.interMatrix.adjugate.map (Int.cast : ℤ → ℚ) :=
      adjugate_map_intCast G.interMatrix
    rw [← hq_det, ← hq_adj, hmul, hq_adj_map]
    ext i
    simp [Matrix.mulVec, dotProduct]
  rw [hadj]
  exact ofCycle_mem_integralLattice _

/-- Multiplying any element of `L'` by `(G.interMatrix.det).natAbs` yields an integral cycle. -/
theorem natAbs_det_smul_mem_integralLattice (G : ResolutionGraph ι) {x : ι → ℚ}
    (hx : x ∈ G.dualLattice) : G.interMatrix.det.natAbs • x ∈ integralLattice ι := by
  have hdet : G.interMatrix.det • x ∈ integralLattice ι := by
    rw [← Int.cast_smul_eq_zsmul ℚ]
    exact G.det_smul_mem_integralLattice hx
  rw [← natCast_zsmul]
  rcases Int.natAbs_eq G.interMatrix.det with hpos | hneg
  · exact hpos ▸ hdet
  · rw [show (G.interMatrix.det.natAbs : ℤ) • x = -(G.interMatrix.det • x) from by
      rw [← neg_smul]; conv_rhs => rw [hneg, neg_neg]]
    exact hdet.neg

/-- The integral lattice `L` viewed as an additive subgroup of `G.dualLattice`. -/
def integralSubgroup (G : ResolutionGraph ι) : AddSubgroup G.dualLattice where
  carrier := {x | IsIntegralCycle x.1}
  zero_mem' := isIntegralCycle_zero
  add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg

@[simp, grind =] theorem mem_integralSubgroup (G : ResolutionGraph ι) (x : G.dualLattice) :
    x ∈ G.integralSubgroup ↔ IsIntegralCycle x.1 := Iff.rfl

/-- The **discriminant group** `H = L' / L` of a resolution graph `G`. -/
abbrev discriminantGroup (G : ResolutionGraph ι) := G.dualLattice ⧸ G.integralSubgroup

theorem natAbs_det_nsmul_eq_zero_discriminantGroup (G : ResolutionGraph ι)
    (h : G.discriminantGroup) : G.interMatrix.det.natAbs • h = 0 := by
  induction h using QuotientAddGroup.induction_on with
  | H x =>
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, mem_integralSubgroup]
    exact G.natAbs_det_smul_mem_integralLattice x.2

/-- Finiteness of the discriminant group `H = L' / L`. -/
instance instFiniteDiscriminantGroup (G : ResolutionGraph ι) : Finite G.discriminantGroup := by
  let d : ℕ := G.interMatrix.det.natAbs
  have hd_pos : 0 < d := Int.natAbs_pos.mpr G.det_interMatrix_ne_zero
  let _ : NeZero d := ⟨hd_pos.ne'⟩
  let φ : (ι → ℤ) →+ G.discriminantGroup :=
    (QuotientAddGroup.mk' G.integralSubgroup).comp G.dualLatticeEquiv.symm.toAddMonoidHom
  have hφ_surj : Function.Surjective φ := fun h ↦ by
    induction h using QuotientAddGroup.induction_on with
    | H x => refine ⟨G.dualLatticeEquiv x, by simp [φ]⟩
  let ψ : (ι → ZMod d) → G.discriminantGroup :=
    fun z ↦ φ (fun i ↦ (z i).val)
  have hψ_surj : Function.Surjective ψ := fun h ↦ by
    obtain ⟨a, rfl⟩ := hφ_surj h
    refine ⟨fun i ↦ (a i : ZMod d), ?_⟩
    have hdiff : (fun i ↦ ((a i : ZMod d).val : ℤ)) - a =
        fun i ↦ (d : ℤ) * ((((a i : ZMod d).val : ℤ) - a i) / (d : ℤ)) := by
      ext i
      have hdvd : (d : ℤ) ∣ (((a i : ZMod d).val : ℤ) - a i) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        simp
      change (((a i : ZMod d).val : ℤ) - a i) = _
      rw [Int.mul_ediv_cancel' hdvd]
    have hsub : φ (fun i ↦ ((a i : ZMod d).val : ℤ)) - φ a = 0 := by
      rw [← map_sub, hdiff]
      have hmul : (fun i ↦ (d : ℤ) * ((((a i : ZMod d).val : ℤ) - a i) / (d : ℤ))) =
          d • (fun i ↦ ((((a i : ZMod d).val : ℤ) - a i) / (d : ℤ))) := by
        ext i; simp
      rw [hmul, map_nsmul]
      exact G.natAbs_det_nsmul_eq_zero_discriminantGroup _
    exact sub_eq_zero.mp hsub
  exact Finite.of_surjective ψ hψ_surj

/-- A weighted resolution graph has a **rational homology sphere link** (`ℚHS³`) if every
component has genus `0`, distinct components meet in at most one point (`interMatrix i j ≤ 1`),
and the dual graph is acyclic. -/
def IsRationalHomologySphere (G : ResolutionGraph ι) : Prop :=
  (∀ i : ι, G.genus i = 0) ∧ (∀ i j : ι, i ≠ j → G.interMatrix i j ≤ 1) ∧ G.dualGraph.IsAcyclic

theorem isRationalHomologySphere_def (G : ResolutionGraph ι) :
    G.IsRationalHomologySphere =
      ((∀ i : ι, G.genus i = 0) ∧ (∀ i j : ι, i ≠ j → G.interMatrix i j ≤ 1) ∧
        G.dualGraph.IsAcyclic) := rfl

@[simp, grind =] theorem isRationalHomologySphere_iff (G : ResolutionGraph ι) :
    G.IsRationalHomologySphere ↔
      (∀ i : ι, G.genus i = 0) ∧ (∀ i j : ι, i ≠ j → G.interMatrix i j ≤ 1) ∧
        G.dualGraph.IsAcyclic := Iff.rfl

end DualLatticeAndDiscriminant

section CanonicalCycleAndEulerQ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **rational canonical cycle** `Z_K = -K_X ∈ L'`, uniquely determined by the adjunction
equations `(Z_K, E_i) = E_i^2 + 2 - 2 g_i`. -/
noncomputable def canonicalCycle (G : ResolutionGraph ι) : ι → ℚ :=
  ∑ i : ι, (G.canonicalInter (basisCycle i) : ℚ) • G.dualBasis i

theorem canonicalCycle_def (G : ResolutionGraph ι) :
    G.canonicalCycle = ∑ i : ι, (G.canonicalInter (basisCycle i) : ℚ) • G.dualBasis i := rfl

theorem interQ_canonicalCycle_basisCycle_eq_neg_canonicalInter (G : ResolutionGraph ι) (i : ι) :
    G.interQ G.canonicalCycle (ofCycle (basisCycle i)) =
      -(G.canonicalInter (basisCycle i) : ℚ) := by
  rw [canonicalCycle_def, G.interQ_sum_left]
  simp [G.interQ_smul_left]

/-- Adjunction equation `(Z_K, E_i) = E_i^2 + 2 - 2 g_i`. -/
@[simp, grind =] theorem interQ_canonicalCycle_basisCycle (G : ResolutionGraph ι) (i : ι) :
    G.interQ G.canonicalCycle (ofCycle (basisCycle i)) =
      ((G.interMatrix i i + 2 - 2 * (G.genus i : ℤ) : ℤ) : ℚ) := by
  rw [G.interQ_canonicalCycle_basisCycle_eq_neg_canonicalInter, canonicalInter_basisCycle]
  push_cast; ring

theorem canonicalCycle_eq_iff (G : ResolutionGraph ι) (z : ι → ℚ) :
    G.canonicalCycle = z ↔
      ∀ i : ι, G.interQ z (ofCycle (basisCycle i)) =
        ((G.interMatrix i i + 2 - 2 * (G.genus i : ℤ) : ℤ) : ℚ) :=
  ⟨by rintro rfl i; exact G.interQ_canonicalCycle_basisCycle i,
    fun h ↦ G.eq_of_forall_interQ_basisCycle_eq fun i ↦ by
      rw [G.interQ_canonicalCycle_basisCycle i, h i]⟩

theorem interQ_canonicalCycle_ofCycle (G : ResolutionGraph ι) (D : ExceptionalCycle ι) :
    G.interQ G.canonicalCycle (ofCycle D) = -(G.canonicalInter D : ℚ) := by
  rw [G.interQ_eq_sum_interQ_basisCycle, canonicalInter_def, Int.cast_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [ofCycle_apply, G.interQ_canonicalCycle_basisCycle_eq_neg_canonicalInter,
      canonicalInter_basisCycle, Int.cast_mul]; ring

/-- The canonical cycle `Z_K` belongs to the dual lattice `L'`. -/
theorem canonicalCycle_mem_dualLattice (G : ResolutionGraph ι) :
    G.canonicalCycle ∈ G.dualLattice := fun i ↦
  ⟨G.interMatrix i i + 2 - 2 * (G.genus i : ℤ), G.interQ_canonicalCycle_basisCycle i⟩

/-- Rational Riemann–Roch cycle Euler characteristic `χ(x) = -(x, x - Z_K) / 2` on `L ⊗ ℚ`. -/
noncomputable def cycleEulerQ (G : ResolutionGraph ι) (x : ι → ℚ) : ℚ :=
  -G.interQ x (x - G.canonicalCycle) / 2

theorem cycleEulerQ_def (G : ResolutionGraph ι) (x : ι → ℚ) :
    G.cycleEulerQ x = -G.interQ x (x - G.canonicalCycle) / 2 := rfl

@[simp] theorem cycleEulerQ_zero (G : ResolutionGraph ι) : G.cycleEulerQ 0 = 0 := by
  simp [cycleEulerQ_def]

/-- Agreement of rational `cycleEulerQ` with integral `cycleEuler` on `ofCycle l`. -/
@[simp] theorem cycleEulerQ_ofCycle (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.cycleEulerQ (ofCycle l) = (G.cycleEuler l : ℚ) := by
  have h2 := congrArg (Int.cast : ℤ → ℚ) (G.two_mul_cycleEuler l)
  push_cast at h2
  rw [cycleEulerQ_def, G.interQ_sub_right, G.interQ_ofCycle,
    G.interQ_symm (ofCycle l) G.canonicalCycle, G.interQ_canonicalCycle_ofCycle]
  linarith

/-- Compatibility with `cycleEuler_eq_interQ` naming. -/
theorem cycleEuler_eq_interQ (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    (G.cycleEuler l : ℚ) = -G.interQ (ofCycle l) (ofCycle l - G.canonicalCycle) / 2 :=
  (G.cycleEulerQ_ofCycle l).symm

theorem cycleEulerQ_add (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.cycleEulerQ (x + y) = G.cycleEulerQ x + G.cycleEulerQ y - G.interQ x y := by
  simp only [cycleEulerQ_def, G.interQ_add_left, G.interQ_sub_right, G.interQ_add_right,
    G.interQ_symm y x]
  ring

theorem cycleEulerQ_neg (G : ResolutionGraph ι) (x : ι → ℚ) :
    G.cycleEulerQ (-x) = G.cycleEulerQ x - G.interQ G.canonicalCycle x := by
  simp only [cycleEulerQ_def, G.interQ_sub_right, G.interQ_neg_left, G.interQ_neg_right,
    G.interQ_symm x G.canonicalCycle]
  ring

theorem cycleEulerQ_sub (G : ResolutionGraph ι) (x y : ι → ℚ) :
    G.cycleEulerQ (x - y) =
      G.cycleEulerQ x + G.cycleEulerQ y + G.interQ x y - G.interQ G.canonicalCycle y := by
  rw [sub_eq_add_neg, G.cycleEulerQ_add, G.cycleEulerQ_neg, G.interQ_neg_right]; ring

theorem cycleEulerQ_add_dualBasis (G : ResolutionGraph ι) (x : ι → ℚ) (i : ι) :
    G.cycleEulerQ (x + G.dualBasis i) = G.cycleEulerQ x + G.cycleEulerQ (G.dualBasis i) + x i := by
  rw [G.cycleEulerQ_add, G.interQ_right_dualBasis]; ring

theorem cycleEuler_sub (G : ResolutionGraph ι) (A B : ι → ℤ) :
    G.cycleEuler (A - B) =
      G.cycleEuler A + G.cycleEuler B + G.inter A B + G.canonicalInter B := by
  have h1 : ((G.cycleEuler (A - B) : ℤ) : ℚ) =
      ((G.cycleEuler A + G.cycleEuler B + G.inter A B + G.canonicalInter B : ℤ) : ℚ) := by
    rw [← G.cycleEulerQ_ofCycle, ofCycle_sub, G.cycleEulerQ_sub, G.cycleEulerQ_ofCycle,
      G.cycleEulerQ_ofCycle, G.interQ_ofCycle, G.interQ_canonicalCycle_ofCycle]
    push_cast; ring
  exact Int.cast_injective h1

/-- A resolution graph is numerically Gorenstein iff `G.canonicalCycle` is an integral cycle. -/
theorem hasIntegralCanonicalCycle_iff_isIntegralCycle (G : ResolutionGraph ι) :
    G.HasIntegralCanonicalCycle ↔ IsIntegralCycle G.canonicalCycle := by
  refine ⟨?_, ?_⟩
  · rintro ⟨K, hK⟩
    have heq : G.canonicalCycle = ofCycle (-K) :=
      (G.canonicalCycle_eq_iff (ofCycle (-K))).mpr fun i ↦ by
        rw [G.interQ_ofCycle]
        have hneg : G.inter (-K) (basisCycle i) = -G.inter K (basisCycle i) := by
          simpa using G.inter_sub_left 0 K (basisCycle i)
        rw [hneg, hK i, canonicalInter_basisCycle]
        push_cast; ring
    rw [heq]; exact isIntegralCycle_ofCycle (-K)
  · intro h
    obtain ⟨Z, hZ⟩ := isIntegralCycle_iff_exists_ofCycle.mp h
    refine ⟨-Z, fun i ↦ ?_⟩
    have hi := (G.canonicalCycle_eq_iff G.canonicalCycle).mp rfl i
    rw [← hZ, G.interQ_ofCycle] at hi
    have hiZ : G.inter Z (basisCycle i) = G.interMatrix i i + 2 - 2 * (G.genus i : ℤ) :=
      Int.cast_injective hi
    have hneg : G.inter (-Z) (basisCycle i) = -G.inter Z (basisCycle i) := by
      simpa using G.inter_sub_left 0 Z (basisCycle i)
    rw [hneg, hiZ, canonicalInter_basisCycle]; ring

/-- On any minimal resolution graph, the canonical cycle `Z_K` is nonnegative (`0 ≤ Z_K`). -/
theorem canonicalCycle_nonneg_of_isMinimal (G : ResolutionGraph ι) (hmin : G.IsMinimal) :
    0 ≤ G.canonicalCycle := by
  rw [canonicalCycle_def]
  refine Finset.sum_nonneg fun i _ ↦ smul_nonneg ?_ (fun j ↦ G.dualBasis_nonneg i j)
  have hc : 0 ≤ G.canonicalInter (basisCycle i) := by
    rw [canonicalInter_basisCycle]
    rcases Nat.eq_zero_or_pos (G.genus i) with hg0 | hgp
    · have := hmin i hg0; simp [hg0]; omega
    · have := G.interMatrix_diag_neg i; omega
  exact_mod_cast hc

end CanonicalCycleAndEulerQ

section LipmanConesAndClosure
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **rational Lipman cone** `𝒮_ℚ = {x ∈ L ⊗ ℚ | ∀ j, (x, E_j) ≤ 0}`. -/
def ratLipmanCone (G : ResolutionGraph ι) : Set (ι → ℚ) :=
  {x | ∀ j : ι, G.interQ x (ofCycle (basisCycle j)) ≤ 0}

@[simp, grind =] theorem mem_ratLipmanCone (G : ResolutionGraph ι) {x : ι → ℚ} :
    x ∈ G.ratLipmanCone ↔ ∀ j : ι, G.interQ x (ofCycle (basisCycle j)) ≤ 0 := Iff.rfl

/-- The **dual Lipman cone** `𝒮' = 𝒮_ℚ ∩ L'`. -/
def dualLipmanCone (G : ResolutionGraph ι) : Set (ι → ℚ) :=
  {x ∈ G.dualLattice | ∀ j : ι, G.interQ x (ofCycle (basisCycle j)) ≤ 0}

@[simp, grind =] theorem mem_dualLipmanCone (G : ResolutionGraph ι) {x : ι → ℚ} :
    x ∈ G.dualLipmanCone ↔ x ∈ G.dualLattice ∧ x ∈ G.ratLipmanCone := Iff.rfl

/-- The **integral Lipman cone** `𝒮 = {l ∈ L | ∀ j, (l, E_j) ≤ 0}`. -/
def lipmanCone (G : ResolutionGraph ι) : Set (ExceptionalCycle ι) :=
  {l | ∀ j : ι, G.inter l (basisCycle j) ≤ 0}

@[simp, grind =] theorem mem_lipmanCone (G : ResolutionGraph ι) {l : ExceptionalCycle ι} :
    l ∈ G.lipmanCone ↔ ∀ j : ι, G.inter l (basisCycle j) ≤ 0 := Iff.rfl

theorem mem_lipmanCone_iff_isAntiNef (G : ResolutionGraph ι) {l : ExceptionalCycle ι} :
    l ∈ G.lipmanCone ↔ G.IsAntiNef l := Iff.rfl

theorem ofCycle_mem_ratLipmanCone_iff (G : ResolutionGraph ι) {l : ExceptionalCycle ι} :
    ofCycle l ∈ G.ratLipmanCone ↔ l ∈ G.lipmanCone := by
  simp only [mem_ratLipmanCone, mem_lipmanCone, interQ_ofCycle]
  exact forall_congr' fun _ ↦ Int.cast_nonpos

theorem ofCycle_mem_dualLipmanCone_iff (G : ResolutionGraph ι) {l : ExceptionalCycle ι} :
    ofCycle l ∈ G.dualLipmanCone ↔ l ∈ G.lipmanCone := by
  simp [G.ofCycle_mem_dualLattice l, G.ofCycle_mem_ratLipmanCone_iff]

theorem dualBasis_mem_ratLipmanCone (G : ResolutionGraph ι) (i : ι) :
    G.dualBasis i ∈ G.ratLipmanCone := fun j ↦ by
  by_cases hji : j = i <;> simp [hji]

theorem dualBasis_mem_dualLipmanCone (G : ResolutionGraph ι) (i : ι) :
    G.dualBasis i ∈ G.dualLipmanCone :=
  ⟨G.dualBasis_mem_dualLattice i, G.dualBasis_mem_ratLipmanCone i⟩

/-- Every element of `ratLipmanCone` is coordinatewise nonnegative (`0 ≤ x`). -/
theorem nonneg_of_mem_ratLipmanCone (G : ResolutionGraph ι) {x : ι → ℚ}
    (hx : x ∈ G.ratLipmanCone) : 0 ≤ x := by
  rw [G.eq_sum_neg_interQ_basisCycle_smul_dualBasis x]
  exact Finset.sum_nonneg fun i _ ↦
    smul_nonneg (neg_nonneg.mpr (hx i)) (fun j ↦ G.dualBasis_nonneg i j)

theorem pos_of_mem_ratLipmanCone (G : ResolutionGraph ι) {x : ι → ℚ}
    (hx : x ∈ G.ratLipmanCone) (hne : x ≠ 0) : 0 < x :=
  lt_of_le_of_ne (G.nonneg_of_mem_ratLipmanCone hx) hne.symm

/-- On a connected resolution graph, every nonzero element of `ratLipmanCone` is strictly
positive at every vertex. -/
theorem apply_pos_of_mem_ratLipmanCone_of_isConnected (G : ResolutionGraph ι)
    (hG : G.IsConnected) {x : ι → ℚ} (hx : x ∈ G.ratLipmanCone) (hne : x ≠ 0) (j : ι) :
    0 < x j := by
  have hnn : 0 ≤ x := G.nonneg_of_mem_ratLipmanCone hx
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hne
  have hi₀_pos : 0 < x i₀ := lt_of_le_of_ne (hnn i₀) hi₀.symm
  obtain ⟨w⟩ := hG.preconnected i₀ j
  have hprop : ∀ {a b : ι}, G.dualGraph.Walk a b → 0 < x a → 0 < x b := by
    intro a b walk ha; induction walk with
    | nil => exact ha
    | @cons a c _ hadj _ ih =>
      refine ih ?_; by_contra hc
      have hxc : x c = 0 := le_antisymm (not_lt.mp hc) (hnn c)
      have hge : x a * (G.interMatrix a c : ℚ) ≤ G.interQ x (ofCycle (basisCycle c)) := by
        rw [G.interQ_basisCycle_right]
        refine Finset.single_le_sum (f := fun k ↦ x k * (G.interMatrix k c : ℚ))
          (fun k _ ↦ ?_) (Finset.mem_univ a)
        by_cases hkc : k = c; · subst hkc; simp [hxc]
        · exact mul_nonneg (hnn k) (by exact_mod_cast G.interMatrix_offDiag_nonneg k c hkc)
      have hpos : 0 < x a * (G.interMatrix a c : ℚ) := mul_pos ha (Int.cast_pos.mpr hadj.2)
      exact not_lt_of_ge (hx c) (lt_of_lt_of_le hpos hge)
  exact hprop w hi₀_pos

/-- On a connected resolution graph, every coordinate of every antidual basis vector `E_i^*`
is strictly positive (`0 < E_i^* j`). -/
theorem dualBasis_pos_of_isConnected (G : ResolutionGraph ι) (hG : G.IsConnected) (i j : ι) :
    0 < G.dualBasis i j :=
  G.apply_pos_of_mem_ratLipmanCone_of_isConnected hG (G.dualBasis_mem_ratLipmanCone i)
    (G.dualBasis_pos i).ne' j

theorem mem_ratLipmanCone_iff_exists_nonneg_sum (G : ResolutionGraph ι) {x : ι → ℚ} :
    x ∈ G.ratLipmanCone ↔ ∃ c : ι → ℚ, (∀ i : ι, 0 ≤ c i) ∧ x = ∑ i : ι, c i • G.dualBasis i := by
  refine ⟨fun hx ↦ ⟨fun i ↦ -G.interQ x (ofCycle (basisCycle i)), fun i ↦ neg_nonneg.mpr (hx i),
    G.eq_sum_neg_interQ_basisCycle_smul_dualBasis x⟩, ?_⟩
  rintro ⟨c, hc, rfl⟩ j
  rw [G.interQ_sum_left]
  simp only [G.interQ_smul_left, G.interQ_dualBasis_basisCycle, mul_ite, mul_neg, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_nonpos]
  exact hc j

/-- `𝒮'` is the `ℕ`-monoid generated by `{E_i^*}_{i ∈ ι}`. -/
theorem mem_dualLipmanCone_iff_exists_nat_sum (G : ResolutionGraph ι) {x : ι → ℚ} :
    x ∈ G.dualLipmanCone ↔ ∃ c : ι → ℕ, x = ∑ i : ι, (c i : ℚ) • G.dualBasis i := by
  refine ⟨fun ⟨hxL, hxS⟩ ↦ ?_, ?_⟩
  · refine ⟨fun i ↦ (-⌊G.interQ x (ofCycle (basisCycle i))⌋).toNat, ?_⟩
    conv_lhs => rw [G.eq_sum_neg_interQ_basisCycle_smul_dualBasis x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨n, hn⟩ := hxL i
    have hn_nonpos : n ≤ 0 := Int.cast_nonpos.mp (hn ▸ hxS i)
    have hcoeff : -G.interQ x (ofCycle (basisCycle i)) =
        (((-⌊G.interQ x (ofCycle (basisCycle i))⌋).toNat : ℕ) : ℚ) := by
      rw [hn, Int.floor_intCast, ← Int.cast_neg]
      exact_mod_cast (Int.toNat_of_nonneg (neg_nonneg.mpr hn_nonpos)).symm
    rw [hcoeff]
  · rintro ⟨c, rfl⟩
    refine ⟨(G.mem_dualLattice_iff_exists_int_sum).mpr ⟨fun i ↦ (c i : ℤ), by simp⟩, fun j ↦ ?_⟩
    rw [G.interQ_sum_left]
    simp only [G.interQ_smul_left, G.interQ_dualBasis_basisCycle, mul_ite, mul_neg, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, neg_nonpos]
    exact Nat.cast_nonneg _

theorem zero_mem_ratLipmanCone (G : ResolutionGraph ι) : (0 : ι → ℚ) ∈ G.ratLipmanCone :=
  fun j ↦ by simp

theorem add_mem_ratLipmanCone (G : ResolutionGraph ι) {x y : ι → ℚ}
    (hx : x ∈ G.ratLipmanCone) (hy : y ∈ G.ratLipmanCone) : x + y ∈ G.ratLipmanCone :=
  fun j ↦ by rw [G.interQ_add_left]; exact add_nonpos (hx j) (hy j)

theorem smul_mem_ratLipmanCone (G : ResolutionGraph ι) {x : ι → ℚ} {c : ℚ}
    (hc : 0 ≤ c) (hx : x ∈ G.ratLipmanCone) : c • x ∈ G.ratLipmanCone :=
  fun j ↦ by rw [G.interQ_smul_left]; exact mul_nonpos_of_nonneg_of_nonpos hc (hx j)

theorem zero_mem_dualLipmanCone (G : ResolutionGraph ι) : (0 : ι → ℚ) ∈ G.dualLipmanCone :=
  ⟨G.dualLattice.zero_mem, G.zero_mem_ratLipmanCone⟩

theorem add_mem_dualLipmanCone (G : ResolutionGraph ι) {x y : ι → ℚ}
    (hx : x ∈ G.dualLipmanCone) (hy : y ∈ G.dualLipmanCone) : x + y ∈ G.dualLipmanCone :=
  ⟨G.dualLattice.add_mem hx.1 hy.1, G.add_mem_ratLipmanCone hx.2 hy.2⟩

theorem nsmul_mem_dualLipmanCone (G : ResolutionGraph ι) {x : ι → ℚ} (n : ℕ)
    (hx : x ∈ G.dualLipmanCone) : n • x ∈ G.dualLipmanCone := by
  refine ⟨G.dualLattice.nsmul_mem hx.1 n, ?_⟩
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact G.smul_mem_ratLipmanCone (Nat.cast_nonneg n) hx.2

/-- Closure of the rational Lipman cone `𝒮_ℚ` under pointwise minimum `x ⊓ y`. -/
theorem inf_mem_ratLipmanCone (G : ResolutionGraph ι) {x y : ι → ℚ}
    (hx : x ∈ G.ratLipmanCone) (hy : y ∈ G.ratLipmanCone) : x ⊓ y ∈ G.ratLipmanCone := by
  intro j
  have hle : ∀ {u v : ι → ℚ}, u ≤ v → u j = v j →
      G.interQ u (ofCycle (basisCycle j)) ≤ G.interQ v (ofCycle (basisCycle j)) := by
    intro u v huv heq
    rw [G.interQ_basisCycle_right, G.interQ_basisCycle_right]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hij : i = j; · subst hij; rw [heq]
    · exact mul_le_mul_of_nonneg_right (huv i)
        (by exact_mod_cast G.interMatrix_offDiag_nonneg i j hij)
  rcases le_total (x j) (y j) with hxy | hyx
  · exact (hle inf_le_left (inf_of_le_left hxy)).trans (hx j)
  · exact (hle inf_le_right (inf_of_le_right hyx)).trans (hy j)

theorem zero_mem_lipmanCone (G : ResolutionGraph ι) : (0 : ExceptionalCycle ι) ∈ G.lipmanCone :=
  fun j ↦ by simp

theorem add_mem_lipmanCone (G : ResolutionGraph ι) {l₁ l₂ : ExceptionalCycle ι}
    (h₁ : l₁ ∈ G.lipmanCone) (h₂ : l₂ ∈ G.lipmanCone) : l₁ + l₂ ∈ G.lipmanCone :=
  fun j ↦ by rw [G.inter_add_left]; exact add_nonpos (h₁ j) (h₂ j)

theorem inf_mem_lipmanCone (G : ResolutionGraph ι) {l₁ l₂ : ExceptionalCycle ι}
    (h₁ : l₁ ∈ G.lipmanCone) (h₂ : l₂ ∈ G.lipmanCone) : l₁ ⊓ l₂ ∈ G.lipmanCone :=
  ((G.mem_lipmanCone_iff_isAntiNef.mp h₁).inf (G.mem_lipmanCone_iff_isAntiNef.mp h₂))

/-- Existence and uniqueness of the Artin–Laufer minimal anti-nef cycle `s ≥ l` in `𝒮`. -/
theorem existsUnique_lipmanClosure (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    ∃! s : ExceptionalCycle ι, (s ∈ G.lipmanCone ∧ l ≤ s) ∧
      ∀ t : ExceptionalCycle ι, t ∈ G.lipmanCone → l ≤ t → s ≤ t := by
  classical
  let S : Set (ExceptionalCycle ι) := {s | s ∈ G.lipmanCone ∧ l ≤ s}
  have hne : ((fun s : ExceptionalCycle ι ↦ ∑ i : ι, (s i).toNat) '' S).Nonempty := by
    let N : ℤ := ∑ i : ι, ((l i).toNat : ℤ)
    let u : ExceptionalCycle ι := N • G.fundamentalCycle
    have hN_nn : 0 ≤ N := Finset.sum_nonneg fun i _ ↦ Int.natCast_nonneg _
    have hu_ant : u ∈ G.lipmanCone := fun j ↦ by
      have : G.inter u (basisCycle j) = N * G.inter G.fundamentalCycle (basisCycle j) := by
        simp only [u, inter_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [this]
      exact mul_nonpos_of_nonneg_of_nonpos hN_nn (G.fundamentalCycle_isAntiNef j)
    have hlu : l ≤ u := fun i ↦ by
      have hli : l i ≤ ((l i).toNat : ℤ) := by omega
      have hleN : ((l i).toNat : ℤ) ≤ N :=
        Finset.single_le_sum (f := fun k ↦ ((l k).toNat : ℤ))
          (fun _ _ ↦ Int.natCast_nonneg _) (Finset.mem_univ i)
      have h1 : 1 ≤ G.fundamentalCycle i := G.one_le_fundamentalCycle i
      change l i ≤ N * G.fundamentalCycle i
      nlinarith
    exact ⟨_, ⟨u, ⟨hu_ant, hlu⟩, rfl⟩⟩
  obtain ⟨s₀, hs₀S, hmin⟩ := Nat.find_spec hne; dsimp only at hmin
  have hs₀_le : ∀ t ∈ S, s₀ ≤ t := fun t ht ↦ by
    have hinf : s₀ ⊓ t ∈ S := ⟨G.inf_mem_lipmanCone hs₀S.1 ht.1, fun i ↦ le_inf (hs₀S.2 i) (ht.2 i)⟩
    have hs₀_nn : 0 ≤ s₀ := (G.mem_lipmanCone_iff_isAntiNef.mp hs₀S.1).nonneg
    have hinf_nn : 0 ≤ s₀ ⊓ t := (G.mem_lipmanCone_iff_isAntiNef.mp hinf.1).nonneg
    have hterm : ∀ i ∈ (Finset.univ : Finset ι), ((s₀ ⊓ t) i).toNat ≤ (s₀ i).toNat :=
      fun i _ ↦ Int.toNat_le_toNat (inf_le_left (a := s₀) (b := t) i)
    have hall := (Finset.sum_eq_sum_iff_of_le hterm).mp
      (le_antisymm (Finset.sum_le_sum hterm) (hmin ▸ Nat.find_min' hne ⟨s₀ ⊓ t, hinf, rfl⟩))
    intro i
    have hi := congrArg (Nat.cast : ℕ → ℤ) (hall i (Finset.mem_univ i))
    rw [Int.toNat_of_nonneg (hinf_nn i), Int.toNat_of_nonneg (hs₀_nn i)] at hi
    exact hi ▸ inf_le_right (a := s₀) (b := t) i
  refine ⟨s₀, ⟨hs₀S, fun t ht hlt ↦ hs₀_le t ⟨ht, hlt⟩⟩, fun s₁ ⟨hs₁S, hs₁_le⟩ ↦
    le_antisymm (hs₁_le s₀ hs₀S.1 hs₀S.2) (hs₀_le s₁ hs₁S)⟩

/-- The **Artin–Laufer Lipman closure** `G.lipmanClosure l`: the unique minimal anti-nef
integral cycle `s ∈ 𝒮` satisfying `l ≤ s`. -/
noncomputable def lipmanClosure (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    ExceptionalCycle ι :=
  (G.existsUnique_lipmanClosure l).choose

theorem lipmanClosure_def (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.lipmanClosure l = (G.existsUnique_lipmanClosure l).choose := rfl

theorem lipmanClosure_mem_lipmanCone (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.lipmanClosure l ∈ G.lipmanCone :=
  (G.existsUnique_lipmanClosure l).choose_spec.1.1.1

theorem le_lipmanClosure (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    l ≤ G.lipmanClosure l :=
  (G.existsUnique_lipmanClosure l).choose_spec.1.1.2

theorem lipmanClosure_nonneg (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    0 ≤ G.lipmanClosure l :=
  (G.mem_lipmanCone_iff_isAntiNef.mp (G.lipmanClosure_mem_lipmanCone l)).nonneg

theorem lipmanClosure_le (G : ResolutionGraph ι) {l s : ExceptionalCycle ι}
    (hs : s ∈ G.lipmanCone) (hls : l ≤ s) : G.lipmanClosure l ≤ s :=
  (G.existsUnique_lipmanClosure l).choose_spec.1.2 s hs hls

theorem lipmanClosure_eq_iff (G : ResolutionGraph ι) (l s : ExceptionalCycle ι) :
    G.lipmanClosure l = s ↔
      (s ∈ G.lipmanCone ∧ l ≤ s) ∧ ∀ t : ExceptionalCycle ι, t ∈ G.lipmanCone → l ≤ t → s ≤ t :=
  ⟨by rintro rfl; exact (G.existsUnique_lipmanClosure l).choose_spec.1,
    fun h ↦ (G.existsUnique_lipmanClosure l).unique
      (G.existsUnique_lipmanClosure l).choose_spec.1 h⟩

theorem lipmanClosure_mono (G : ResolutionGraph ι) {l₁ l₂ : ExceptionalCycle ι} (h : l₁ ≤ l₂) :
    G.lipmanClosure l₁ ≤ G.lipmanClosure l₂ :=
  G.lipmanClosure_le (G.lipmanClosure_mem_lipmanCone l₂) (h.trans (G.le_lipmanClosure l₂))

@[simp] theorem lipmanClosure_idem (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.lipmanClosure (G.lipmanClosure l) = G.lipmanClosure l :=
  le_antisymm (G.lipmanClosure_le (G.lipmanClosure_mem_lipmanCone l) le_rfl)
    (G.le_lipmanClosure _)

@[simp] theorem lipmanClosure_eq_self_iff (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.lipmanClosure l = l ↔ l ∈ G.lipmanCone :=
  ⟨fun h ↦ h ▸ G.lipmanClosure_mem_lipmanCone l,
    fun hl ↦ le_antisymm (G.lipmanClosure_le hl le_rfl) (G.le_lipmanClosure l)⟩

@[simp] theorem lipmanClosure_zero (G : ResolutionGraph ι) :
    G.lipmanClosure 0 = 0 :=
  (G.lipmanClosure_eq_self_iff 0).mpr G.zero_mem_lipmanCone

theorem lipmanClosure_sup_zero (G : ResolutionGraph ι) (l : ExceptionalCycle ι) :
    G.lipmanClosure l = G.lipmanClosure (l ⊔ 0) :=
  le_antisymm
    (G.lipmanClosure_mono le_sup_left)
    (G.lipmanClosure_le (G.lipmanClosure_mem_lipmanCone l)
      (sup_le (G.le_lipmanClosure l) (G.lipmanClosure_nonneg l)))

end LipmanConesAndClosure

section EffectiveDivisorsAndJumpSupport

/-- The integral threshold cycle `L(c) = ⌊Z_K + c F⌋` associated with a rational cycle `F`
and real parameter `c : ℝ`. -/
noncomputable def effectiveCycleAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (F : ι → ℚ) (c : ℝ) : ExceptionalCycle ι :=
  floorCycleR (fun i ↦ (G.canonicalCycle i : ℝ) + c * (F i : ℝ))

theorem effectiveCycleAt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (F : ι → ℚ) (c : ℝ) :
    G.effectiveCycleAt F c = floorCycleR (fun i ↦ (G.canonicalCycle i : ℝ) + c * (F i : ℝ)) := rfl

@[simp, grind =] theorem effectiveCycleAt_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : ResolutionGraph ι) (F : ι → ℚ) (c : ℝ) (i : ι) :
    G.effectiveCycleAt F c i = ⌊(G.canonicalCycle i : ℝ) + c * (F i : ℝ)⌋ := rfl

/-- Monotonicity of `c ↦ ⌊c * F + Z⌋` in `c` when `0 ≤ F`. -/
theorem floorCycleR_linear_mono {ι : Type*} {F Z : ι → ℚ} (hF : 0 ≤ F) {c₁ c₂ : ℝ}
    (hc : c₁ ≤ c₂) :
    floorCycleR (fun i ↦ c₁ * (F i : ℝ) + (Z i : ℝ)) ≤
      floorCycleR (fun i ↦ c₂ * (F i : ℝ) + (Z i : ℝ)) :=
  floorCycleR_mono fun i ↦ add_le_add_left
    (mul_le_mul_of_nonneg_right hc (Rat.cast_nonneg.mpr (hF i))) _

theorem effectiveCycleAt_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ResolutionGraph ι)
    {F : ι → ℚ} (hF : 0 ≤ F) {c₁ c₂ : ℝ} (hc : c₁ ≤ c₂) :
    G.effectiveCycleAt F c₁ ≤ G.effectiveCycleAt F c₂ := by
  simpa only [effectiveCycleAt_def, add_comm] using
    floorCycleR_linear_mono (Z := G.canonicalCycle) hF hc

/-- Right-continuity: `c' ↦ ⌊c' * F + Z⌋` is locally constant on `[c, c + ε)` for small `ε > 0`. -/
theorem exists_floorCycleR_linear_eq_on_Ico {ι : Type*} [Finite ι] (c : ℝ) {F : ι → ℚ}
    (hF : ∀ i : ι, 0 < F i) (Z : ι → ℚ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ c' ∈ Set.Ico c (c + ε),
      floorCycleR (fun i ↦ c' * (F i : ℝ) + (Z i : ℝ)) =
        floorCycleR (fun i ↦ c * (F i : ℝ) + (Z i : ℝ)) := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  by_cases hι : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun _ _ ↦ funext fun i ↦ isEmptyElim i⟩
  · have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hι)
    let bound : ι → ℝ := fun i ↦
      (((⌊c * (F i : ℝ) + (Z i : ℝ)⌋ + 1 : ℤ) : ℝ) - (c * (F i : ℝ) + (Z i : ℝ))) / (F i : ℝ)
    have hbound_pos : ∀ i : ι, 0 < bound i := fun i ↦ by
      have hlt : c * (F i : ℝ) + (Z i : ℝ) < ((⌊c * (F i : ℝ) + (Z i : ℝ)⌋ + 1 : ℤ) : ℝ) := by
        push_cast; exact Int.lt_floor_add_one _
      exact div_pos (sub_pos.mpr hlt) (Rat.cast_pos.mpr (hF i))
    let ε : ℝ := Finset.univ.inf' hne bound
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hbound_pos i
    refine ⟨ε, hε_pos, fun c' hc' ↦ funext fun i ↦ ?_⟩
    have hc_le : c ≤ c' := hc'.1
    have hε_le : ε ≤ bound i := Finset.inf'_le bound (Finset.mem_univ i)
    have hc'_lt : c' < c + bound i := by linarith [hc'.2]
    have hF_pos : (0 : ℝ) < (F i : ℝ) := Rat.cast_pos.mpr (hF i)
    have hlo : (⌊c * (F i : ℝ) + (Z i : ℝ)⌋ : ℝ) ≤ c' * (F i : ℝ) + (Z i : ℝ) :=
      (Int.floor_le _).trans (add_le_add_left (mul_le_mul_of_nonneg_right hc_le hF_pos.le) _)
    have hhi : c' * (F i : ℝ) + (Z i : ℝ) < (⌊c * (F i : ℝ) + (Z i : ℝ)⌋ : ℝ) + 1 := by
      have hmul : (c' - c) * (F i : ℝ) <
          ((⌊c * (F i : ℝ) + (Z i : ℝ)⌋ + 1 : ℤ) : ℝ) - (c * (F i : ℝ) + (Z i : ℝ)) := by
        rw [← lt_div_iff₀ hF_pos]; linarith
      push_cast at hmul; linarith
    exact Int.floor_eq_iff.mpr ⟨hlo, hhi⟩

/-- Left-limit jump formula: for small `δ > 0`,
`⌊(c - δ) * F + Z⌋ = ⌊c * F + Z⌋ - reducedCycle (jumpSupport c F Z)`. -/
theorem exists_floorCycleR_linear_sub_eq_sub_reducedCycle {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) {F : ι → ℚ} (hF : ∀ i : ι, 0 < F i) (Z : ι → ℚ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ ∈ Set.Ioo 0 ε,
      floorCycleR (fun i ↦ (c - δ) * (F i : ℝ) + (Z i : ℝ)) =
        floorCycleR (fun i ↦ c * (F i : ℝ) + (Z i : ℝ)) - reducedCycle (jumpSupport c F Z) := by
  classical
  by_cases hι : IsEmpty ι
  · exact ⟨1, zero_lt_one, fun _ _ ↦ funext fun i ↦ isEmptyElim i⟩
  · have hne : (Finset.univ : Finset ι).Nonempty :=
      Finset.univ_nonempty_iff.mpr (not_isEmpty_iff.mp hι)
    let gap : ι → ℝ := fun i ↦
      if (∃ k : ℤ, c * (F i : ℝ) + (Z i : ℝ) = k) then 1 / (F i : ℝ)
      else (c * (F i : ℝ) + (Z i : ℝ) - (⌊c * (F i : ℝ) + (Z i : ℝ)⌋ : ℝ)) / (F i : ℝ)
    have hgap_pos : ∀ i : ι, 0 < gap i := fun i ↦ by
      have hF_pos : (0 : ℝ) < (F i : ℝ) := Rat.cast_pos.mpr (hF i)
      dsimp [gap]; split_ifs with hi
      · exact div_pos zero_lt_one hF_pos
      · refine div_pos (sub_pos.mpr ?_) hF_pos
        exact lt_of_le_of_ne (Int.floor_le _) fun heq ↦ hi ⟨⌊c * (F i : ℝ) + (Z i : ℝ)⌋, heq.symm⟩
    let ε : ℝ := Finset.univ.inf' hne gap
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hgap_pos i
    refine ⟨ε, hε_pos, fun δ hδ ↦ funext fun i ↦ ?_⟩
    have hF_pos : (0 : ℝ) < (F i : ℝ) := Rat.cast_pos.mpr (hF i)
    have hδ_pos : 0 < δ := hδ.1
    have hδ_lt : δ < gap i := lt_of_lt_of_le hδ.2 (Finset.inf'_le gap (Finset.mem_univ i))
    by_cases hi : i ∈ jumpSupport c F Z
    · obtain ⟨k, hk⟩ := mem_jumpSupport.mp hi
      have hfl : ⌊c * (F i : ℝ) + (Z i : ℝ)⌋ = k := by rw [hk, Int.floor_intCast]
      have hgap_i : gap i = 1 / (F i : ℝ) := by simp [gap, hk]
      rw [hgap_i, lt_div_iff₀ hF_pos] at hδ_lt
      have hsub_eq : (c - δ) * (F i : ℝ) + (Z i : ℝ) = (k : ℝ) - δ * (F i : ℝ) := by
        rw [sub_mul]; linarith
      have hlo : ((k - 1 : ℤ) : ℝ) ≤ (c - δ) * (F i : ℝ) + (Z i : ℝ) := by
        push_cast; linarith
      have hhi : (c - δ) * (F i : ℝ) + (Z i : ℝ) < ((k - 1 : ℤ) : ℝ) + 1 := by
        push_cast; linarith [mul_pos hδ_pos hF_pos]
      change ⌊(c - δ) * (F i : ℝ) + (Z i : ℝ)⌋ =
        ⌊c * (F i : ℝ) + (Z i : ℝ)⌋ - reducedCycle (jumpSupport c F Z) i
      rw [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩, hfl, reducedCycle_apply]; simp [hi]
    · have hnot : ¬ ∃ k : ℤ, c * (F i : ℝ) + (Z i : ℝ) = k := by simpa using hi
      have hgap_i : gap i =
          (c * (F i : ℝ) + (Z i : ℝ) - (⌊c * (F i : ℝ) + (Z i : ℝ)⌋ : ℝ)) / (F i : ℝ) := by
        simp [gap, hnot]
      rw [hgap_i, lt_div_iff₀ hF_pos] at hδ_lt
      have hlo : (⌊c * (F i : ℝ) + (Z i : ℝ)⌋ : ℝ) ≤ (c - δ) * (F i : ℝ) + (Z i : ℝ) := by
        rw [sub_mul]; linarith
      have hhi : (c - δ) * (F i : ℝ) + (Z i : ℝ) <
          (⌊c * (F i : ℝ) + (Z i : ℝ)⌋ : ℝ) + 1 := by
        have h1 := Int.lt_floor_add_one (c * (F i : ℝ) + (Z i : ℝ))
        rw [sub_mul]; linarith [mul_pos hδ_pos hF_pos]
      change ⌊(c - δ) * (F i : ℝ) + (Z i : ℝ)⌋ =
        ⌊c * (F i : ℝ) + (Z i : ℝ)⌋ - reducedCycle (jumpSupport c F Z) i
      rw [Int.floor_eq_iff.mpr ⟨hlo, hhi⟩, reducedCycle_apply]; simp [hi]

/-- Every jump point is rational of the form `(k - Z i) / F i`. -/
theorem jumpSupport_nonempty_iff {ι : Type*} [Fintype ι] (c : ℝ) {F : ι → ℚ}
    (hF : ∀ i : ι, F i ≠ 0) (Z : ι → ℚ) :
    (jumpSupport c F Z).Nonempty ↔
      ∃ (i : ι) (k : ℤ), c = (((k - Z i) / F i : ℚ) : ℝ) := by
  refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨i, k, hc⟩ ↦ ⟨i, mem_jumpSupport.mpr ⟨k, ?_⟩⟩⟩
  · obtain ⟨k, hk⟩ := mem_jumpSupport.mp hi
    refine ⟨i, k, ?_⟩
    have hFi : (F i : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hF i)
    push_cast
    exact (eq_div_iff hFi).mpr (by linarith)
  · have hFi : (F i : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr (hF i)
    rw [hc]; push_cast; rw [div_mul_cancel₀ _ hFi]; ring

/-- Finiteness (discreteness) of jump points on every bounded interval `[a, b]`. -/
theorem finite_jumpPoints_Icc {ι : Type*} [Fintype ι] {F : ι → ℚ} (hF : ∀ i : ι, 0 < F i)
    (Z : ι → ℚ) (a b : ℝ) :
    {c ∈ Set.Icc a b | (jumpSupport c F Z).Nonempty}.Finite := by
  have hsub : {c ∈ Set.Icc a b | (jumpSupport c F Z).Nonempty} ⊆
      ⋃ i : ι, (fun k : ℤ ↦ ((k : ℝ) - (Z i : ℝ)) / (F i : ℝ)) ''
        ((Finset.Icc ⌈a * (F i : ℝ) + (Z i : ℝ)⌉ ⌊b * (F i : ℝ) + (Z i : ℝ)⌋ : Finset ℤ) :
          Set ℤ) := by
    intro c ⟨hc, i, hi⟩
    obtain ⟨k, hk⟩ := mem_jumpSupport.mp hi
    have hFi : (0 : ℝ) < (F i : ℝ) := Rat.cast_pos.mpr (hF i)
    refine Set.mem_iUnion.mpr ⟨i, k, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_Icc]
      refine ⟨Int.ceil_le.mpr ?_, Int.le_floor.mpr ?_⟩
      · have h1 : a * (F i : ℝ) ≤ c * (F i : ℝ) := mul_le_mul_of_nonneg_right hc.1 hFi.le
        linarith
      · have h2 : c * (F i : ℝ) ≤ b * (F i : ℝ) := mul_le_mul_of_nonneg_right hc.2 hFi.le
        linarith
    · exact (div_eq_iff hFi.ne').mpr (by linarith)
  exact (Set.finite_iUnion fun i ↦ (Finset.finite_toSet _).image _).subset hsub

/-- `1`-periodicity of `jumpSupport` when `F` is an integral cycle (`IsIntegralCycle F`). -/
theorem jumpSupport_add_one {ι : Type*} [Fintype ι] (c : ℝ) {F : ι → ℚ} (hF : IsIntegralCycle F)
    (Z : ι → ℚ) :
    jumpSupport (c + 1) F Z = jumpSupport c F Z := by
  ext i
  obtain ⟨m, hm⟩ := hF i
  simp only [mem_jumpSupport, hm, Rat.cast_intCast]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k - m, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k + m, ?_⟩⟩
  · push_cast; linarith
  · push_cast; linarith

theorem effectiveCycleAt_add_one {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ResolutionGraph ι)
    (c : ℝ) (D : ExceptionalCycle ι) :
    G.effectiveCycleAt (ofCycle D) (c + 1) = G.effectiveCycleAt (ofCycle D) c + D := by
  ext i
  simp only [effectiveCycleAt_apply, Pi.add_apply]
  have heq : (G.canonicalCycle i : ℝ) + (c + 1) * (ofCycle D i : ℝ) =
      ((G.canonicalCycle i : ℝ) + c * (ofCycle D i : ℝ)) + (D i : ℝ) := by
    simp [ofCycle_apply]; ring
  rw [heq, Int.floor_add_intCast]

end EffectiveDivisorsAndJumpSupport

section NonvacuityWitnesses

/-- Single `(-1)`-curve resolution graph of `\mathrm{Bl}_0(\mathbb{A}^2_\mathbb{C})`. -/
def blowupOriginGraph : ResolutionGraph (Fin 1) where
  interMatrix := Matrix.of fun _ _ ↦ -1
  genus _ := 0
  interMatrix_isSymm := by ext i j; simp
  interMatrix_diag_neg _ := by simp
  interMatrix_offDiag_nonneg i j hij := absurd (Subsingleton.elim i j) hij
  neg_interMatrix_posDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.isHermitian_iff_isSymm]; ext i j; simp, fun x hx ↦ ?_⟩
    have hform : star x ⬝ᵥ (-(Matrix.of fun _ _ : Fin 1 ↦ (-1 : ℤ)).map
        (Int.cast : ℤ → ℚ)) *ᵥ x = (x 0) ^ 2 := by
      simp [star_trivial, dotProduct, Matrix.mulVec, sq]
    rw [hform]
    exact sq_pos_of_ne_zero fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)

@[simp] theorem blowupOriginGraph_interMatrix (i j : Fin 1) :
    blowupOriginGraph.interMatrix i j = -1 := rfl

@[simp] theorem blowupOriginGraph_genus (i : Fin 1) :
    blowupOriginGraph.genus i = 0 := rfl

theorem canonicalCycle_blowupOriginGraph : blowupOriginGraph.canonicalCycle = ![-1] := by
  refine (blowupOriginGraph.canonicalCycle_eq_iff _).mpr fun i ↦ ?_
  fin_cases i; simp [ResolutionGraph.interQ_basisCycle_right, blowupOriginGraph]

/-- Explicit antidual basis `E_0^* = (2/3, 1/3)` for the `A_2` resolution graph. -/
theorem dualBasis_a2ResolutionGraph_zero :
    a2ResolutionGraph.dualBasis 0 = ![2 / 3, 1 / 3] := by
  refine a2ResolutionGraph.eq_of_forall_interQ_basisCycle_eq fun j ↦ ?_
  rw [a2ResolutionGraph.interQ_dualBasis_basisCycle, a2ResolutionGraph.interQ_basisCycle_right]
  fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- Explicit antidual basis `E_1^* = (1/3, 2/3)` for the `A_2` resolution graph. -/
theorem dualBasis_a2ResolutionGraph_one :
    a2ResolutionGraph.dualBasis 1 = ![1 / 3, 2 / 3] := by
  refine a2ResolutionGraph.eq_of_forall_interQ_basisCycle_eq fun j ↦ ?_
  rw [a2ResolutionGraph.interQ_dualBasis_basisCycle, a2ResolutionGraph.interQ_basisCycle_right]
  fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num

/-- The `A_2` resolution graph has vanishing canonical cycle `Z_K = 0`. -/
theorem canonicalCycle_a2ResolutionGraph : a2ResolutionGraph.canonicalCycle = 0 :=
  (a2ResolutionGraph.canonicalCycle_eq_iff 0).mpr fun i ↦ by fin_cases i <;> simp

/-- The non-Gorenstein elliptic graph `ellipticFin3ResolutionGraph` has non-integral canonical
cycle `Z_K = (3/2, 3/4, 3/4)`. -/
theorem canonicalCycle_ellipticFin3ResolutionGraph :
    ellipticFin3ResolutionGraph.canonicalCycle = ![3 / 2, 3 / 4, 3 / 4] := by
  refine (ellipticFin3ResolutionGraph.canonicalCycle_eq_iff _).mpr fun i ↦ ?_
  rw [ellipticFin3ResolutionGraph.interQ_basisCycle_right]
  fin_cases i <;>
    simp [Fin.sum_univ_three, ellipticFin3ResolutionGraph_interMatrix,
      ellipticFin3ResolutionGraph_genus] <;>
    norm_num

/-- Non-vacuity and sharpness witnesses for `dualBasis`, `canonicalCycle`, `dualLattice`, and
`ratLipmanCone` vs `dualLipmanCone`:
* `a2ResolutionGraph` has `dualBasis 0 = ![2/3, 1/3]`, `dualBasis 1 = ![1/3, 2/3]`, and
  `canonicalCycle = 0` (integral);
* `ellipticFin3ResolutionGraph` has `canonicalCycle = ![3/2, 3/4, 3/4] ∉ integralLattice`;
* `E_0^* ⊓ E_1^* = ![1/3, 1/3]` on `a2ResolutionGraph` lies in `ratLipmanCone` (`𝒮_ℚ`)
  but not in `dualLattice` (`L'`), proving `dualLipmanCone` (`𝒮'`) is not `⊓`-closed. -/
theorem exists_dualLattice_nonvacuity_witnesses :
    (a2ResolutionGraph.dualBasis 0 = ![2 / 3, 1 / 3] ∧
      a2ResolutionGraph.dualBasis 1 = ![1 / 3, 2 / 3] ∧
      a2ResolutionGraph.canonicalCycle = 0) ∧
    (ellipticFin3ResolutionGraph.canonicalCycle = ![3 / 2, 3 / 4, 3 / 4] ∧
      ¬ IsIntegralCycle ellipticFin3ResolutionGraph.canonicalCycle) ∧
    (a2ResolutionGraph.dualBasis 0 ⊓ a2ResolutionGraph.dualBasis 1 ∈
        a2ResolutionGraph.ratLipmanCone ∧
      a2ResolutionGraph.dualBasis 0 ⊓ a2ResolutionGraph.dualBasis 1 ∉
        a2ResolutionGraph.dualLattice) := by
  refine ⟨⟨dualBasis_a2ResolutionGraph_zero, dualBasis_a2ResolutionGraph_one,
      canonicalCycle_a2ResolutionGraph⟩,
    ⟨canonicalCycle_ellipticFin3ResolutionGraph, fun hint ↦ ?_⟩,
    ⟨a2ResolutionGraph.inf_mem_ratLipmanCone (a2ResolutionGraph.dualBasis_mem_ratLipmanCone 0)
      (a2ResolutionGraph.dualBasis_mem_ratLipmanCone 1), fun hmem ↦ ?_⟩⟩
  · rw [canonicalCycle_ellipticFin3ResolutionGraph] at hint
    obtain ⟨n, hn⟩ := hint 0
    simp only [Fin.isValue, Matrix.cons_val_zero] at hn
    have h1 : (1 : ℚ) < (n : ℚ) := by linarith
    have h2 : (n : ℚ) < 2 := by linarith
    have h1' : (1 : ℤ) < n := Int.cast_lt.mp h1
    have h2' : n < 2 := Int.cast_lt.mp h2
    omega
  · obtain ⟨n, hn⟩ := hmem 0
    rw [dualBasis_a2ResolutionGraph_zero, dualBasis_a2ResolutionGraph_one] at hn
    simp only [ResolutionGraph.interQ_basisCycle_right, Fin.sum_univ_two, Fin.isValue,
      Pi.inf_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      a2ResolutionGraph_interMatrix, ↓reduceIte, Int.cast_neg, Int.cast_ofNat,
      Fin.reduceEq, Int.cast_one] at hn
    have hmin1 : min (2 / 3 : ℚ) (1 / 3) = 1 / 3 := by norm_num
    have hmin2 : min (1 / 3 : ℚ) (2 / 3) = 1 / 3 := by norm_num
    rw [hmin1, hmin2] at hn
    have h1 : (-1 : ℚ) < (n : ℚ) := by linarith
    have h2 : (n : ℚ) < 0 := by linarith
    have h1' : (-1 : ℤ) < n := Int.cast_lt.mp h1
    have h2' : n < 0 := Int.cast_lt.mp h2
    omega

end NonvacuityWitnesses

end ResolutionGraph

end AlgebraicGeometry
