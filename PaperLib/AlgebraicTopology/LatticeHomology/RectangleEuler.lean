module

public import PaperLib.AlgebraicTopology.LatticeHomology.CubicalChain
public import PaperLib.LowDimTopology.Plumbing.ChainSymmetry
public import PaperLib.LowDimTopology.Plumbing.DisjointUnion.CubeProduct
public import Mathlib.Data.Pi.Interval

import TauCeti.Data.Finset.Basic

/-!
# Weighted Cubical Euler Characteristics and Finite Lattice Rectangles

Weighted cubical Euler characteristics over a commutative ring, cube containment and reflection
across $K \in \mathbb{Z}^V$, finite cube sets on $[a, b] \subseteq \mathbb{Z}^V$, local alternating
weights, direction-invariance, disjoint-union splitting, hyperplane Mayer–Vietoris slicing,
codimension-$1$ slice reduction, boundary cancellation, and `Fin 2` witnesses.

## Main declarations
- `TauCeti.weightedCubeEuler`, `TauCeti.allowedCubeDirs`, `TauCeti.rectangleCubes`,
  `TauCeti.localAltCubeWeight`, `TauCeti.nemethiRectEuler`: weighted cubical Euler invariants,
  admissible directions, finite rectangle cubes, and local alternating cube weights.
- `TauCeti.PlumbingCube.reflectAcross`, `TauCeti.PlumbingCube.reflectAcross_zero`,
  `TauCeti.PlumbingCube.inDomain_Icc_iff`, `TauCeti.PlumbingCube.inDomain_Icc_reflectAcross_iff`:
  involutive cube reflection across $K \in \mathbb{Z}^V$ and containment on `Set.Icc a b`.
- `TauCeti.IsDirInvariantAt`, `TauCeti.IsCompatibleWeightOn.isDirInvariantAt_iff`,
  `TauCeti.weightedCubeEuler_rectangleCubes_sum_mul`, `TauCeti.nemethiRectEuler_sum_mul`:
  direction-invariance, powerset cancellation, compatibility, and `V₁ ⊕ V₂` splitting.
- `TauCeti.weightedCubeEuler_rectangleCubes_slice`, `TauCeti.nemethiRectEuler_eq_add_sub_update`,
  `TauCeti.sliceVecLift`, `TauCeti.sliceCubeLift`, `TauCeti.sliceCubeWeight`,
  `TauCeti.nemethiRectEuler_eq_sum_Icc_sub_one_sub`,
  `TauCeti.weightedCubeEuler_rectangleCubes_update_right_sub`,
  `TauCeti.nemethiRectEuler_update_right_sub_eq_sum_localAltCubeWeight`,
  `TauCeti.nemethiRectEuler_update_left_sub_eq_reflectAcross`: Mayer–Vietoris slicing, slice
  reduction, and boundary cancellation.
-/

@[expose] public section

namespace TauCeti

/-! ### Weighted cubical Euler characteristics on finite cube sets -/
section WeightedCubeEuler
variable {V R : Type*} [CommRing R]
/-- Even-sign weighted Euler characteristic $\chi_w(C) = \sum_{c \in C} (-1)^{\dim(c)} w(c)$. -/
def weightedCubeEuler (w : PlumbingCube V → R) (C : Finset (PlumbingCube V)) : R :=
  ∑ c ∈ C, (-1 : R) ^ c.dimension * w c

/-- Defining formula for `TauCeti.weightedCubeEuler`. -/
theorem weightedCubeEuler_def (w : PlumbingCube V → R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler w C = ∑ c ∈ C, (-1 : R) ^ c.dimension * w c := rfl

/-- The weighted cubical Euler characteristic of the empty cube set is $0$. -/
@[simp, grind =] theorem weightedCubeEuler_empty (w : PlumbingCube V → R) :
    weightedCubeEuler w ∅ = 0 := by simp [weightedCubeEuler_def]

/-- Disjoint-union additivity of `TauCeti.weightedCubeEuler`. -/
@[simp, grind =] theorem weightedCubeEuler_disjUnion (w : PlumbingCube V → R)
    (C₁ C₂ : Finset (PlumbingCube V)) (h : Disjoint C₁ C₂) :
    weightedCubeEuler w (C₁.disjUnion C₂ h) = weightedCubeEuler w C₁ + weightedCubeEuler w C₂ :=
  Finset.sum_disjUnion h

/-- Inclusion–exclusion on $C_1 \cup C_2$ for `TauCeti.weightedCubeEuler`. -/
theorem weightedCubeEuler_union [DecidableEq (PlumbingCube V)] (w : PlumbingCube V → R)
    (C₁ C₂ : Finset (PlumbingCube V)) : weightedCubeEuler w (C₁ ∪ C₂) =
      weightedCubeEuler w C₁ + weightedCubeEuler w C₂ - weightedCubeEuler w (C₁ ∩ C₂) := by
  have h := Finset.sum_union_inter (s₁ := C₁) (s₂ := C₂)
    (f := fun c ↦ (-1 : R) ^ c.dimension * w c)
  simp only [← weightedCubeEuler_def] at h; exact eq_sub_of_add_eq h

/-- Additivity of `TauCeti.weightedCubeEuler` in the cube weight $w$. -/
theorem weightedCubeEuler_add (w₁ w₂ : PlumbingCube V → R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler (w₁ + w₂) C = weightedCubeEuler w₁ C + weightedCubeEuler w₂ C := by
  simp only [weightedCubeEuler_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Compatibility of `TauCeti.weightedCubeEuler` with negation of cube weights. -/
theorem weightedCubeEuler_neg (w : PlumbingCube V → R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler (-w) C = -weightedCubeEuler w C := by
  simp only [weightedCubeEuler_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Compatibility of `TauCeti.weightedCubeEuler` with subtraction of cube weights. -/
theorem weightedCubeEuler_sub (w₁ w₂ : PlumbingCube V → R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler (w₁ - w₂) C = weightedCubeEuler w₁ C - weightedCubeEuler w₂ C := by
  rw [sub_eq_add_neg, weightedCubeEuler_add, weightedCubeEuler_neg, ← sub_eq_add_neg]

/-- Scalar linearity of `TauCeti.weightedCubeEuler` over $R$. -/
theorem weightedCubeEuler_smul (r : R) (w : PlumbingCube V → R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler (r • w) C = r * weightedCubeEuler w C := by
  simp_rw [weightedCubeEuler_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- Constant-weight evaluation for `TauCeti.weightedCubeEuler`. -/
theorem weightedCubeEuler_const (r : R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler (fun _ ↦ r) C = (∑ c ∈ C, (-1 : R) ^ c.dimension) * r := by
  rw [weightedCubeEuler_def, Finset.sum_mul]

/-- Constant-shift formula for `TauCeti.weightedCubeEuler`. -/
theorem weightedCubeEuler_add_const (w : PlumbingCube V → R) (r : R) (C : Finset (PlumbingCube V)) :
    weightedCubeEuler (fun c ↦ w c + r) C =
      weightedCubeEuler w C + (∑ c ∈ C, (-1 : R) ^ c.dimension) * r :=
  (weightedCubeEuler_add w (fun _ ↦ r) C).trans (congrArg _ (weightedCubeEuler_const r C))
end WeightedCubeEuler

/-! ### Cube reflection across $K \in \mathbb{Z}^V$ and containment in order rectangles -/
namespace PlumbingCube
section ReflectAndRectangles
variable {V : Type*} [DecidableEq V]
/-- Cube reflection across $K \in \mathbb{Z}^V$, sending $c = (l, I)$ to $(K - l - E_I, I)$. -/
def reflectAcross (K : V → ℤ) : PlumbingCube V ≃ PlumbingCube V where
  toFun c := ⟨K - c.base - cubeIndicator c.directions, c.directions⟩
  invFun c := ⟨K - c.base - cubeIndicator c.directions, c.directions⟩
  left_inv c := PlumbingCube.ext (funext fun v ↦ by simp only [Pi.sub_apply]; ring) rfl
  right_inv c := PlumbingCube.ext (funext fun v ↦ by simp only [Pi.sub_apply]; ring) rfl

/-- Defining formula for `TauCeti.PlumbingCube.reflectAcross`. -/
theorem reflectAcross_def (K : V → ℤ) (c : PlumbingCube V) :
    reflectAcross K c = ⟨K - c.base - cubeIndicator c.directions, c.directions⟩ := rfl

/-- Action of `reflectAcross K` on a cube constructor `⟨x, I⟩`. -/
@[simp, grind =] theorem reflectAcross_mk (K x : V → ℤ) (I : Finset V) :
    reflectAcross K (⟨x, I⟩ : PlumbingCube V) = ⟨K - x - cubeIndicator I, I⟩ := rfl

/-- The base vertex of `reflectAcross K c` is $K - c.\mathrm{base} - E_{c.\mathrm{directions}}$. -/
@[simp, grind =] theorem reflectAcross_base (K : V → ℤ) (c : PlumbingCube V) :
    (reflectAcross K c).base = K - c.base - cubeIndicator c.directions := rfl

/-- Reflection across $K$ preserves the direction set of a cube. -/
@[simp, grind =] theorem reflectAcross_directions (K : V → ℤ) (c : PlumbingCube V) :
    (reflectAcross K c).directions = c.directions := rfl

/-- Cube reflection across $K$ is an involution on $\mathcal{Q}(V)$. -/
@[simp, grind =] theorem reflectAcross_reflectAcross (K : V → ℤ) (c : PlumbingCube V) :
    reflectAcross K (reflectAcross K c) = c := (reflectAcross K).left_inv c

/-- `TauCeti.PlumbingCube.reflectAcross` is its own inverse equivalence. -/
@[simp] theorem reflectAcross_symm (K : V → ℤ) :
    (reflectAcross K : PlumbingCube V ≃ PlumbingCube V).symm = reflectAcross K := rfl

/-- Cube reflection across $K$ preserves cubical dimension. -/
@[simp] theorem dimension_reflectAcross (K : V → ℤ) (c : PlumbingCube V) :
    (reflectAcross K c).dimension = c.dimension := rfl

/-- At $K = 0$, `reflectAcross` agrees with antipodal reflection `PlumbingCube.reflect`. -/
@[simp] theorem reflectAcross_zero :
    reflectAcross (0 : V → ℤ) = (reflect : PlumbingCube V ≃ PlumbingCube V) :=
  Equiv.ext fun c ↦ PlumbingCube.ext
    (funext fun v ↦ by simp [cubeIndicator_apply, Finset.sum_apply, Pi.single_apply]) (by simp)

/-- A cube $c = (l, I)$ lies in $[a, b]$ iff $a \le l$ and $l + E_I \le b$. -/
theorem inDomain_Icc_iff {a b : V → ℤ} {c : PlumbingCube V} :
    c.InDomain (Set.Icc a b) ↔ a ≤ c.base ∧ c.base + cubeIndicator c.directions ≤ b := by
  rw [inDomain_iff]; refine ⟨fun hc ↦ ?_, fun ⟨ha, hb⟩ I' hI' ↦ ⟨fun u ↦ ?_, fun u ↦ ?_⟩⟩
  · have h0 := hc ∅ (Finset.empty_subset c.directions)
    rw [cubeIndicator_empty, add_zero] at h0; exact ⟨h0.1, (hc c.directions Finset.Subset.rfl).2⟩
  · have hau : a u ≤ c.base u := ha u; have h0 := cubeIndicator_nonneg I' u
    simp only [Pi.add_apply]; omega
  · have hbu : c.base u + cubeIndicator c.directions u ≤ b u := hb u
    have hm : cubeIndicator I' u ≤ cubeIndicator c.directions u := by
      by_cases hu : u ∈ I' <;> simp only [cubeIndicator_apply, hu, ↓reduceIte]
      · simp [hI' hu]
      · split_ifs <;> omega
    simp only [Pi.add_apply]; omega

/-- Coordinatewise characterization of $c \subseteq [a, b]$ via $a \le l \le b$ and active steps. -/
theorem inDomain_Icc_iff_base_le_and_mem_directions {a b : V → ℤ} {c : PlumbingCube V} :
    c.InDomain (Set.Icc a b) ↔
      a ≤ c.base ∧ c.base ≤ b ∧ ∀ u ∈ c.directions, c.base u + 1 ≤ b u := by
  rw [inDomain_Icc_iff]; refine and_congr_right fun _ ↦ ⟨fun hb ↦ ⟨Pi.le_def.mpr fun u ↦ ?_,
    fun u hu ↦ ?_⟩, fun ⟨hb, hdirs⟩ u ↦ ?_⟩
  · have hbu : c.base u + cubeIndicator c.directions u ≤ b u := hb u
    have h0 := cubeIndicator_nonneg c.directions u; omega
  · simpa [cubeIndicator_apply, hu] using (hb u : c.base u + cubeIndicator c.directions u ≤ b u)
  · simp only [Pi.add_apply, cubeIndicator_apply]; split_ifs with hu
    · exact hdirs u hu
    · simpa using hb u

/-- In a singleton rectangle $[a, a]$, the only contained cube is $(a, \emptyset)$. -/
theorem inDomain_Icc_self_iff {a : V → ℤ} {c : PlumbingCube V} :
    c.InDomain (Set.Icc a a) ↔ c = ⟨a, ∅⟩ := by
  rw [inDomain_Icc_iff_base_le_and_mem_directions]
  refine ⟨fun ⟨ha, hb, hdirs⟩ ↦ ?_, fun h ↦ h ▸ ⟨le_rfl, le_rfl, fun _ hu ↦ by simp at hu⟩⟩
  refine PlumbingCube.ext (le_antisymm hb ha) (Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ ?_)
  have h1 := hdirs u hu; rw [le_antisymm hb ha] at h1; omega

/-- Reflection across $K \in \mathbb{Z}^V$ sends cubes in $[a, b]$ to cubes in $[K - b, K - a]$. -/
theorem inDomain_Icc_reflectAcross_iff (K a b : V → ℤ) (c : PlumbingCube V) :
    (reflectAcross K c).InDomain (Set.Icc (K - b) (K - a)) ↔ c.InDomain (Set.Icc a b) := by
  rw [inDomain_Icc_iff, inDomain_Icc_iff, reflectAcross_base, reflectAcross_directions]
  refine ⟨fun ⟨hle, hge⟩ ↦ ⟨Pi.le_def.mpr fun u ↦ ?_, Pi.le_def.mpr fun u ↦ ?_⟩,
    fun ⟨ha, hb⟩ ↦ ⟨Pi.le_def.mpr fun u ↦ ?_, Pi.le_def.mpr fun u ↦ ?_⟩⟩
  · have h2 := hge u; simp only [Pi.add_apply, Pi.sub_apply] at h2; omega
  · have h1 := hle u; simp only [Pi.add_apply, Pi.sub_apply] at h1 ⊢; omega
  · have hbu : c.base u + cubeIndicator c.directions u ≤ b u := hb u; simp only [Pi.sub_apply]
    omega
  · have hau : a u ≤ c.base u := ha u; simp only [Pi.add_apply, Pi.sub_apply]; omega
end ReflectAndRectangles
end PlumbingCube

/-! ### Direction-invariance, local alternating cube weights, and rectangle compatibility -/
section DirInvariance
variable {V R : Type*}
/-- Direction-invariance of $w : \mathcal{Q}(V) \to R$ along $u \in S$ at $x \in \mathbb{Z}^V$. -/
def IsDirInvariantAt [DecidableEq V] (w : PlumbingCube V → R) (x : V → ℤ) (S : Finset V)
    (u : V) : Prop := u ∈ S ∧ ∀ I ⊆ S, u ∉ I → w ⟨x, insert u I⟩ = w ⟨x, I⟩

/-- Definitional characterization of `TauCeti.IsDirInvariantAt`. -/
@[grind =] theorem isDirInvariantAt_iff [DecidableEq V] (w : PlumbingCube V → R) (x : V → ℤ)
    (S : Finset V) (u : V) :
    IsDirInvariantAt w x S u ↔ u ∈ S ∧ ∀ I ⊆ S, u ∉ I → w ⟨x, insert u I⟩ = w ⟨x, I⟩ := Iff.rfl

/-- Direction-invariance along $u \in S$ annihilates the even-sign alternating powerset sum. -/
theorem sum_powerset_neg_one_pow_eq_zero_of_isDirInvariantAt [CommRing R] [DecidableEq V]
    {w : PlumbingCube V → R} {x : V → ℤ} {S : Finset V} {u : V} (h : IsDirInvariantAt w x S u) :
    ∑ I ∈ S.powerset, (-1 : R) ^ I.card * w ⟨x, I⟩ = 0 := by
  rcases h with ⟨hu, hinv⟩
  rw [← Finset.insert_erase hu, Finset.sum_powerset_insert (Finset.notMem_erase u S),
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun I hI ↦ ?_
  have hIS : I ⊆ S := (Finset.mem_powerset.mp hI).trans (Finset.erase_subset u S)
  have huI : u ∉ I := fun hm ↦ (Finset.notMem_erase u S) (Finset.mem_powerset.mp hI hm)
  rw [Finset.card_insert_of_notMem huI, hinv I hIS huI, pow_succ]; ring

/-- Direction-invariance along $u \in S$ annihilates the odd-sign alternating powerset sum. -/
theorem sum_powerset_neg_one_pow_succ_eq_zero_of_isDirInvariantAt [CommRing R] [DecidableEq V]
    {w : PlumbingCube V → R} {x : V → ℤ} {S : Finset V} {u : V} (h : IsDirInvariantAt w x S u) :
    ∑ I ∈ S.powerset, (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩ = 0 := by
  rw [show (∑ I ∈ S.powerset, (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩) =
      -∑ I ∈ S.powerset, (-1 : R) ^ I.card * w ⟨x, I⟩ by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring,
    sum_powerset_neg_one_pow_eq_zero_of_isDirInvariantAt h, neg_zero]

/-- For $w : \mathcal{Q}(V) \to \mathbb{Z}$ compatible on $D$ and $(x, S) \subseteq D$ ($u \in S$),
direction-invariance along $u$ is equivalent to $w(x, I \cup \{u\}) \le w(x, I)$. -/
theorem IsCompatibleWeightOn.isDirInvariantAt_iff [DecidableEq V] {D : Set (V → ℤ)}
    {w : PlumbingCube V → ℤ} (hw : IsCompatibleWeightOn D w) {x : V → ℤ} {S : Finset V}
    (hc : (PlumbingCube.mk x S).InDomain D) {u : V} (hu : u ∈ S) :
    IsDirInvariantAt w x S u ↔ ∀ I ⊆ S, u ∉ I → w ⟨x, insert u I⟩ ≤ w ⟨x, I⟩ := by
  rw [TauCeti.isDirInvariantAt_iff]
  refine ⟨fun h I hIS huI ↦ (h.2 I hIS huI).le, fun hle ↦ ⟨hu, fun I hIS huI ↦ ?_⟩⟩
  have hcI : (PlumbingCube.mk x (insert u I)).InDomain D := fun J hJ ↦
    hc J (hJ.trans (Finset.insert_subset hu hIS))
  exact le_antisymm (hle I hIS huI)
    (by simpa [Finset.erase_insert huI] using hw.eraseDirection_le hcI (Finset.mem_insert_self u I))

/-- Closed order rectangles $[a, b] \subseteq \mathbb{Z}^V$ over finite $V$ are finite sets. -/
theorem finite_Icc_pi [Finite V] (a b : V → ℤ) : (Set.Icc a b).Finite :=
  Set.Finite.pi' (fun i ↦ Set.finite_Icc (a i) (b i)) |>.subset fun _ h i ↦ ⟨h.1 i, h.2 i⟩

/-- Over finite $V$, every `TauCeti.maxVertexWeight` is compatible on $[a, b]$. -/
theorem isCompatibleWeightOn_Icc_maxVertexWeight [Finite V] [DecidableEq V] (a b : V → ℤ)
    (w₀ : (V → ℤ) → ℤ) : IsCompatibleWeightOn (Set.Icc a b) (maxVertexWeight w₀) :=
  isCompatibleWeightOn_maxVertexWeight fun _ ↦ (finite_Icc_pi a b).subset fun _ hx ↦ hx.1

/-- Over finite $V$, every `TauCeti.plumbingCubeWeight` is compatible on $[a, b]$. -/
theorem isCompatibleWeightOn_Icc_plumbingCubeWeight [Fintype V] [DecidableEq V] (a b : V → ℤ)
    (I : Matrix V V ℤ) (k : V → ℤ) : IsCompatibleWeightOn (Set.Icc a b) (plumbingCubeWeight I k) :=
  isCompatibleWeightOn_plumbingCubeWeight I k fun _ ↦ (Set.finite_Icc a b).subset fun _ hx ↦ hx.1
end DirInvariance

section LocalAltCubeWeight
variable {V R : Type*} [CommRing R] [Fintype V]
/-- Local alternating cube weight $z_w(x) = \sum_{I \subseteq V} (-1)^{|I| + 1} w(x, I)$. -/
def localAltCubeWeight (w : PlumbingCube V → R) (x : V → ℤ) : R :=
  ∑ I : Finset V, (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩

/-- Defining formula for `TauCeti.localAltCubeWeight`. -/
theorem localAltCubeWeight_def (w : PlumbingCube V → R) (x : V → ℤ) :
    localAltCubeWeight w x = ∑ I : Finset V, (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩ := rfl

/-- Additivity of `TauCeti.localAltCubeWeight` in the cube weight $w$. -/
theorem localAltCubeWeight_add (w₁ w₂ : PlumbingCube V → R) (x : V → ℤ) :
    localAltCubeWeight (w₁ + w₂) x = localAltCubeWeight w₁ x + localAltCubeWeight w₂ x := by
  simp only [localAltCubeWeight_def, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Compatibility of `TauCeti.localAltCubeWeight` with negation of cube weights. -/
theorem localAltCubeWeight_neg (w : PlumbingCube V → R) (x : V → ℤ) :
    localAltCubeWeight (-w) x = -localAltCubeWeight w x := by
  simp only [localAltCubeWeight_def, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Compatibility of `TauCeti.localAltCubeWeight` with subtraction of cube weights. -/
theorem localAltCubeWeight_sub (w₁ w₂ : PlumbingCube V → R) (x : V → ℤ) :
    localAltCubeWeight (w₁ - w₂) x = localAltCubeWeight w₁ x - localAltCubeWeight w₂ x := by
  rw [sub_eq_add_neg, localAltCubeWeight_add, localAltCubeWeight_neg, ← sub_eq_add_neg]

/-- Scalar linearity of `TauCeti.localAltCubeWeight` over $R$. -/
theorem localAltCubeWeight_smul (r : R) (w : PlumbingCube V → R) (x : V → ℤ) :
    localAltCubeWeight (r • w) x = r * localAltCubeWeight w x := by
  simp_rw [localAltCubeWeight_def, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_left_comm]

/-- If $w$ is direction-invariant along $u \in V$ at $x$ on `Finset.univ`, then $z_w(x) = 0$. -/
theorem localAltCubeWeight_eq_zero_of_isDirInvariantAt [DecidableEq V] {w : PlumbingCube V → R}
    {x : V → ℤ} {u : V} (h : IsDirInvariantAt w x Finset.univ u) : localAltCubeWeight w x = 0 := by
  rw [localAltCubeWeight_def, ← Finset.powerset_univ]
  exact sum_powerset_neg_one_pow_succ_eq_zero_of_isDirInvariantAt h

/-- On nonempty finite $V$, `TauCeti.localAltCubeWeight` vanishes on every constant weight $r$. -/
theorem localAltCubeWeight_const [Nonempty V] (r : R) (x : V → ℤ) :
    localAltCubeWeight (fun _ : PlumbingCube V ↦ r) x = 0 := by
  classical
  exact ‹Nonempty V›.elim fun u ↦
    localAltCubeWeight_eq_zero_of_isDirInvariantAt ⟨Finset.mem_univ u, fun _ _ _ ↦ rfl⟩

/-- Shifting $w_0$ by $-m$ preserves `localAltCubeWeight` of `maxVertexWeight` on nonempty $V$. -/
theorem localAltCubeWeight_maxVertexWeight_sub_const [DecidableEq V] [Nonempty V]
    (w₀ : (V → ℤ) → ℤ) (m : ℤ) (x : V → ℤ) :
    localAltCubeWeight (maxVertexWeight (fun y ↦ w₀ y - m)) x =
      localAltCubeWeight (maxVertexWeight w₀) x := by
  rw [show maxVertexWeight (fun y ↦ w₀ y - m) = maxVertexWeight w₀ - fun _ ↦ m from
    funext (maxVertexWeight_sub_const w₀ m), localAltCubeWeight_sub, localAltCubeWeight_const,
    sub_zero]
end LocalAltCubeWeight

/-! ### Admissible directions, finite rectangle cubes, and odd/even rectangle Euler invariants -/
section RectangleCubes
variable {V R : Type*}
/-- Admissible unit-step directions $D_b(x) = \{u \in V \mid x_u < b_u\}$ from $x$ within $b$. -/
def allowedCubeDirs [Fintype V] (b x : V → ℤ) : Finset V := Finset.univ.filter (fun u ↦ x u < b u)

/-- Defining formula for `TauCeti.allowedCubeDirs`. -/
theorem allowedCubeDirs_def [Fintype V] (b x : V → ℤ) :
    allowedCubeDirs b x = Finset.univ.filter (fun u ↦ x u < b u) := rfl

/-- Membership characterization for `TauCeti.allowedCubeDirs`: $u \in D_b(x)$ iff $x_u < b_u$. -/
@[simp, grind =] theorem mem_allowedCubeDirs [Fintype V] {b x : V → ℤ} {u : V} :
    u ∈ allowedCubeDirs b x ↔ x u < b u := by simp [allowedCubeDirs_def]

/-- When $x \le b$, a direction set $I$ lies in $D_b(x)$ if and only if $x + E_I \le b$. -/
theorem subset_allowedCubeDirs_iff_of_le [Fintype V] [DecidableEq V] {b x : V → ℤ} (hx : x ≤ b)
    {I : Finset V} : I ⊆ allowedCubeDirs b x ↔ x + cubeIndicator I ≤ b := by
  refine ⟨fun hI u ↦ ?_, fun hle u hu ↦ ?_⟩
  · have hxu : x u ≤ b u := hx u; simp only [Pi.add_apply, cubeIndicator_apply]
    split_ifs with hu
    · have hlt := mem_allowedCubeDirs.mp (hI hu); omega
    · omega
  · have hbu : (x + cubeIndicator I) u ≤ b u := hle u
    simp only [Pi.add_apply, cubeIndicator_apply, hu, ↓reduceIte] at hbu
    exact mem_allowedCubeDirs.mpr (by omega)

/-- When $x \le b$, the admissible direction set $D_b(x)$ is empty if and only if $x = b$. -/
theorem allowedCubeDirs_eq_empty_iff_of_le [Fintype V] {b x : V → ℤ} (hx : x ≤ b) :
    allowedCubeDirs b x = ∅ ↔ x = b := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ funext fun u ↦ le_antisymm (hx u) (not_lt.mp ?_), fun h ↦ h ▸ fun u ↦ by simp⟩
  simpa [mem_allowedCubeDirs] using h u

/-- The admissible direction set $D_b(x)$ equals `Finset.univ` iff $x_u < b_u$ for all $u$. -/
theorem allowedCubeDirs_eq_univ_iff [Fintype V] {b x : V → ℤ} :
    allowedCubeDirs b x = Finset.univ ↔ ∀ u, x u < b u := by
  simp [Finset.eq_univ_iff_forall, mem_allowedCubeDirs]

/-- When $x \le b - 1$, every coordinate direction is admissible: $D_b(x) = V$. -/
theorem allowedCubeDirs_eq_univ_of_le_sub_one [Fintype V] {b x : V → ℤ} (hx : x ≤ b - 1) :
    allowedCubeDirs b x = Finset.univ :=
  allowedCubeDirs_eq_univ_iff.mpr fun u ↦ by
    have h1 : x u ≤ b u - 1 := hx u
    omega

/-- Finite set $\mathcal{Q}([a, b])$ of all cubes $c = (x, I)$ contained in $[a, b]$. -/
def rectangleCubes [Fintype V] [DecidableEq V] (a b : V → ℤ) : Finset (PlumbingCube V) :=
  (Finset.Icc a b).biUnion fun x ↦ (allowedCubeDirs b x).powerset.map
    ⟨fun I ↦ ⟨x, I⟩, fun _ _ h ↦ congrArg PlumbingCube.directions h⟩

/-- Defining formula for `TauCeti.rectangleCubes`. -/
theorem rectangleCubes_def [Fintype V] [DecidableEq V] (a b : V → ℤ) :
    rectangleCubes a b = (Finset.Icc a b).biUnion fun x ↦ (allowedCubeDirs b x).powerset.map
      ⟨fun I ↦ ⟨x, I⟩, fun _ _ h ↦ congrArg PlumbingCube.directions h⟩ := rfl

/-- Membership in `rectangleCubes a b`: $a \le l$ and $l + E_I \le b$. -/
@[simp, grind =] theorem mem_rectangleCubes [Fintype V] [DecidableEq V] {a b : V → ℤ}
    {c : PlumbingCube V} :
    c ∈ rectangleCubes a b ↔ a ≤ c.base ∧ c.base + cubeIndicator c.directions ≤ b := by
  rw [rectangleCubes_def, Finset.mem_biUnion]; constructor
  · rintro ⟨x, hx, hc⟩; rw [Finset.mem_Icc] at hx; rcases Finset.mem_map.mp hc with ⟨I, hI, rfl⟩
    exact ⟨hx.1, (subset_allowedCubeDirs_iff_of_le hx.2).mp (Finset.mem_powerset.mp hI)⟩
  · rintro ⟨ha, hb⟩
    have hxb : c.base ≤ b := Pi.le_def.mpr fun u ↦ by
      have hbu : c.base u + cubeIndicator c.directions u ≤ b u := hb u
      have h0 := cubeIndicator_nonneg c.directions u; omega
    exact ⟨c.base, Finset.mem_Icc.mpr ⟨ha, hxb⟩, Finset.mem_map.mpr ⟨c.directions,
      Finset.mem_powerset.mpr ((subset_allowedCubeDirs_iff_of_le hxb).mpr hb), rfl⟩⟩

/-- A cube belongs to `TauCeti.rectangleCubes` $a$ $b$ if and only if it lies in `Set.Icc a b`. -/
theorem mem_rectangleCubes_iff_inDomain_Icc [Fintype V] [DecidableEq V] {a b : V → ℤ}
    {c : PlumbingCube V} : c ∈ rectangleCubes a b ↔ c.InDomain (Set.Icc a b) :=
  mem_rectangleCubes.trans PlumbingCube.inDomain_Icc_iff.symm

/-- Grouping a sum over `rectangleCubes a b` by $x \in [a, b]$ and $I \subseteq D_b(x)$. -/
theorem sum_rectangleCubes {M : Type*} [AddCommMonoid M] [Fintype V] [DecidableEq V]
    (a b : V → ℤ) (f : PlumbingCube V → M) : ∑ c ∈ rectangleCubes a b, f c =
      ∑ x ∈ Finset.Icc a b, ∑ I ∈ (allowedCubeDirs b x).powerset, f ⟨x, I⟩ := by
  rw [rectangleCubes_def, Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_map _ _ _
  · intro x₁ _ x₂ _ hne s hs₁ hs₂ c hc
    rcases Finset.mem_map.mp (hs₁ hc) with ⟨_, _, h₁⟩
    rcases Finset.mem_map.mp (hs₂ hc) with ⟨_, _, h₂⟩
    exact (hne (congrArg PlumbingCube.base (h₁.trans h₂.symm))).elim

/-- `TauCeti.rectangleCubes` $a$ $b$ is empty if and only if $a \not\le b$. -/
@[simp, grind =] theorem rectangleCubes_eq_empty_iff [Fintype V] [DecidableEq V] {a b : V → ℤ} :
    rectangleCubes a b = ∅ ↔ ¬ a ≤ b := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h hab ↦ h ⟨a, ∅⟩ (mem_rectangleCubes.mpr ⟨le_rfl, by simpa using hab⟩),
    fun hnot c hc ↦ hnot (Pi.le_def.mpr fun u ↦ ?_)⟩
  rcases mem_rectangleCubes.mp hc with ⟨ha, hb⟩
  have hau : a u ≤ c.base u := ha u
  have hbu : c.base u + cubeIndicator c.directions u ≤ b u := hb u
  have h0 := cubeIndicator_nonneg c.directions u; omega

/-- On $[a, a]$, `TauCeti.rectangleCubes` consists solely of $(a, \emptyset)$. -/
@[simp, grind =] theorem rectangleCubes_self [Fintype V] [DecidableEq V] (a : V → ℤ) :
    rectangleCubes a a = {⟨a, ∅⟩} := by
  ext c; simp only [mem_rectangleCubes_iff_inDomain_Icc, PlumbingCube.inDomain_Icc_self_iff,
    Finset.mem_singleton]

/-- Reflection across $K$ maps $\mathcal{Q}([a, b])$ onto $\mathcal{Q}([K - b, K - a])$. -/
theorem map_reflectAcross_rectangleCubes [Fintype V] [DecidableEq V] (K a b : V → ℤ) :
    (rectangleCubes a b).map (PlumbingCube.reflectAcross K).toEmbedding =
      rectangleCubes (K - b) (K - a) := by
  ext c; rw [Finset.mem_map_equiv, PlumbingCube.reflectAcross_symm,
    mem_rectangleCubes_iff_inDomain_Icc, mem_rectangleCubes_iff_inDomain_Icc,
    ← PlumbingCube.inDomain_Icc_reflectAcross_iff K a b (PlumbingCube.reflectAcross K c),
    PlumbingCube.reflectAcross_reflectAcross]

/-- Odd-sign rectangle Euler $\widetilde{\chi}_w(a, b) = \sum_c (-1)^{\dim(c) + 1} w(c)$. -/
def nemethiRectEuler [CommRing R] [Fintype V] [DecidableEq V] (w : PlumbingCube V → R)
    (a b : V → ℤ) : R := ∑ c ∈ rectangleCubes a b, (-1 : R) ^ (c.dimension + 1) * w c

/-- Defining formula for `TauCeti.nemethiRectEuler`. -/
theorem nemethiRectEuler_def [CommRing R] [Fintype V] [DecidableEq V] (w : PlumbingCube V → R)
    (a b : V → ℤ) : nemethiRectEuler w a b =
      ∑ c ∈ rectangleCubes a b, (-1 : R) ^ (c.dimension + 1) * w c := rfl

/-- Exact sign bridge $\widetilde{\chi}_w(a, b) = -\chi_w(\mathcal{Q}([a, b]))$. -/
@[simp, grind =] theorem nemethiRectEuler_eq_neg_weightedCubeEuler [CommRing R] [Fintype V]
    [DecidableEq V] (w : PlumbingCube V → R) (a b : V → ℤ) :
    nemethiRectEuler w a b = -weightedCubeEuler w (rectangleCubes a b) := by
  rw [nemethiRectEuler_def, weightedCubeEuler_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [pow_succ]; ring
end RectangleCubes

section RectangleEulerProperties
variable {V R : Type*} [CommRing R] [Fintype V] [DecidableEq V]
/-- When $a \not\le b$, `TauCeti.weightedCubeEuler` on `rectangleCubes a b` vanishes. -/
theorem weightedCubeEuler_rectangleCubes_of_not_le (w : PlumbingCube V → R) {a b : V → ℤ}
    (h : ¬ a ≤ b) : weightedCubeEuler w (rectangleCubes a b) = 0 := by
  rw [rectangleCubes_eq_empty_iff.mpr h, weightedCubeEuler_empty]

/-- When $a \not\le b$, `TauCeti.nemethiRectEuler` vanishes. -/
theorem nemethiRectEuler_eq_zero_of_not_le (w : PlumbingCube V → R) {a b : V → ℤ} (h : ¬ a ≤ b) :
    nemethiRectEuler w a b = 0 := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_rectangleCubes_of_not_le w h,
    neg_zero]

/-- On $[a, a]$, `TauCeti.weightedCubeEuler` evaluates $w(a, \emptyset)$. -/
theorem weightedCubeEuler_rectangleCubes_self (w : PlumbingCube V → R) (a : V → ℤ) :
    weightedCubeEuler w (rectangleCubes a a) = w ⟨a, ∅⟩ := by
  rw [rectangleCubes_self, weightedCubeEuler_def, Finset.sum_singleton]; simp

/-- On $[a, a]$, `TauCeti.nemethiRectEuler` evaluates $-w(a, \emptyset)$. -/
theorem nemethiRectEuler_self (w : PlumbingCube V → R) (a : V → ℤ) :
    nemethiRectEuler w a a = -w ⟨a, ∅⟩ := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_rectangleCubes_self]

/-- Additivity of `TauCeti.nemethiRectEuler` in the cube weight $w$. -/
theorem nemethiRectEuler_add (w₁ w₂ : PlumbingCube V → R) (a b : V → ℤ) :
    nemethiRectEuler (w₁ + w₂) a b = nemethiRectEuler w₁ a b + nemethiRectEuler w₂ a b := by
  simp only [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_add]; ring

/-- Compatibility of `TauCeti.nemethiRectEuler` with subtraction of cube weights. -/
theorem nemethiRectEuler_sub (w₁ w₂ : PlumbingCube V → R) (a b : V → ℤ) :
    nemethiRectEuler (w₁ - w₂) a b = nemethiRectEuler w₁ a b - nemethiRectEuler w₂ a b := by
  simp only [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_sub]; ring

/-- Compatibility of `TauCeti.nemethiRectEuler` with negation of cube weights. -/
theorem nemethiRectEuler_neg (w : PlumbingCube V → R) (a b : V → ℤ) :
    nemethiRectEuler (-w) a b = -nemethiRectEuler w a b := by
  simp only [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_neg]

/-- Scalar linearity of `TauCeti.nemethiRectEuler` over $R$. -/
theorem nemethiRectEuler_smul (r : R) (w : PlumbingCube V → R) (a b : V → ℤ) :
    nemethiRectEuler (r • w) a b = r * nemethiRectEuler w a b := by
  simp only [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_smul, mul_neg]

/-- Double-sum expansion of `weightedCubeEuler` on `rectangleCubes a b` over $[a, b]$. -/
theorem weightedCubeEuler_rectangleCubes_eq_sum_Icc (w : PlumbingCube V → R) (a b : V → ℤ) :
    weightedCubeEuler w (rectangleCubes a b) =
      ∑ x ∈ Finset.Icc a b, ∑ I ∈ (allowedCubeDirs b x).powerset, (-1 : R) ^ I.card * w ⟨x, I⟩ :=
  sum_rectangleCubes a b (fun c ↦ (-1 : R) ^ c.dimension * w c)

/-- Double-sum expansion of `TauCeti.nemethiRectEuler` over $[a, b]$. -/
theorem nemethiRectEuler_eq_sum_Icc (w : PlumbingCube V → R) (a b : V → ℤ) :
    nemethiRectEuler w a b = ∑ x ∈ Finset.Icc a b,
      ∑ I ∈ (allowedCubeDirs b x).powerset, (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩ :=
  sum_rectangleCubes a b (fun c ↦ (-1 : R) ^ (c.dimension + 1) * w c)

/-- Contractibility of a nonempty lattice rectangle: when $a \le b$, $\chi_1([a, b]) = 1$. -/
theorem sum_neg_one_pow_dimension_rectangleCubes {a b : V → ℤ} (hab : a ≤ b) :
    ∑ c ∈ rectangleCubes a b, (-1 : R) ^ c.dimension = 1 := by
  rw [sum_rectangleCubes]; simp only [PlumbingCube.dimension_mk]
  rw [Finset.sum_eq_single b]
  · simp [(allowedCubeDirs_eq_empty_iff_of_le le_rfl).mpr rfl]
  · intro x hxmem hxne
    have hne : allowedCubeDirs b x ≠ ∅ := fun h ↦
      hxne ((allowedCubeDirs_eq_empty_iff_of_le (Finset.mem_Icc.mp hxmem).2).mp h)
    rw [Finset.sum_powerset_neg_one_pow_card_of_ring, ite_eq_right hne]
  · exact fun hb_not ↦ (hb_not (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)).elim

/-- When $a \le b$, `weightedCubeEuler` of a constant weight $r$ on `rectangleCubes a b` is $r$. -/
theorem weightedCubeEuler_rectangleCubes_const (r : R) {a b : V → ℤ} (hab : a ≤ b) :
    weightedCubeEuler (fun _ ↦ r) (rectangleCubes a b) = r := by
  rw [weightedCubeEuler_const, sum_neg_one_pow_dimension_rectangleCubes hab, one_mul]

/-- When $a \le b$, `nemethiRectEuler` of a constant weight $r$ is $-r$. -/
theorem nemethiRectEuler_const (r : R) {a b : V → ℤ} (hab : a ≤ b) :
    nemethiRectEuler (fun _ ↦ r) a b = -r := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_rectangleCubes_const r hab]

/-- Shifting $w_0$ by $-m$ subtracts $m$ from `weightedCubeEuler` of `maxVertexWeight`. -/
theorem weightedCubeEuler_rectangleCubes_maxVertexWeight_sub_const (w₀ : (V → ℤ) → ℤ) (m : ℤ)
    {a b : V → ℤ} (hab : a ≤ b) :
    weightedCubeEuler (maxVertexWeight (fun x ↦ w₀ x - m)) (rectangleCubes a b) =
      weightedCubeEuler (maxVertexWeight w₀) (rectangleCubes a b) - m := by
  rw [show maxVertexWeight (fun x ↦ w₀ x - m) = maxVertexWeight w₀ - fun _ ↦ m from
    funext (maxVertexWeight_sub_const w₀ m), weightedCubeEuler_sub,
    weightedCubeEuler_rectangleCubes_const m hab]

/-- Shifting $w_0$ by $-m$ adds $m$ to `nemethiRectEuler` of `maxVertexWeight` ($a \le b$). -/
theorem nemethiRectEuler_maxVertexWeight_sub_const (w₀ : (V → ℤ) → ℤ) (m : ℤ)
    {a b : V → ℤ} (hab : a ≤ b) :
    nemethiRectEuler (maxVertexWeight (fun x ↦ w₀ x - m)) a b =
      nemethiRectEuler (maxVertexWeight w₀) a b + m := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    weightedCubeEuler_rectangleCubes_maxVertexWeight_sub_const w₀ m hab]; ring

/-- Reflection reindexing of `weightedCubeEuler` on $\mathcal{Q}([K - b, K - a])$ across $K$. -/
theorem weightedCubeEuler_rectangleCubes_reflectAcross (w : PlumbingCube V → R) (K a b : V → ℤ) :
    weightedCubeEuler w (rectangleCubes (K - b) (K - a)) =
      weightedCubeEuler (fun c ↦ w (PlumbingCube.reflectAcross K c)) (rectangleCubes a b) := by
  rw [weightedCubeEuler_def, ← map_reflectAcross_rectangleCubes K a b, Finset.sum_map,
    weightedCubeEuler_def]
  exact Finset.sum_congr rfl fun c _ ↦ by simp

/-- Reflection reindexing of `nemethiRectEuler` on $[K - b, K - a]$ across $K$. -/
theorem nemethiRectEuler_reflectAcross (w : PlumbingCube V → R) (K a b : V → ℤ) :
    nemethiRectEuler w (K - b) (K - a) =
      nemethiRectEuler (fun c ↦ w (PlumbingCube.reflectAcross K c)) a b := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    weightedCubeEuler_rectangleCubes_reflectAcross]
end RectangleEulerProperties

/-! ### Disjoint-union splitting across `PlumbingCube.sumEquiv` -/
section DisjointUnionSplitting
variable {V₁ V₂ R : Type*} [CommRing R] [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
private lemma rectangleCubes_sum (a b : V₁ ⊕ V₂ → ℤ) :
    rectangleCubes a b = (rectangleCubes (a ∘ Sum.inl) (b ∘ Sum.inl) ×ˢ
      rectangleCubes (a ∘ Sum.inr) (b ∘ Sum.inr)).map (PlumbingCube.sumEquiv V₁ V₂).symm.toEmbedding
    := by
  ext c; rw [Finset.mem_map_equiv]
  simp only [Equiv.symm_symm, PlumbingCube.sumEquiv_apply, Finset.mem_product, mem_rectangleCubes]
  refine ⟨fun ⟨ha, hb⟩ ↦ ⟨⟨Pi.le_def.mpr fun u ↦ ?_, Pi.le_def.mpr fun u ↦ ?_⟩,
      ⟨Pi.le_def.mpr fun u ↦ ?_, Pi.le_def.mpr fun u ↦ ?_⟩⟩,
    fun ⟨⟨ha₁, hb₁⟩, ⟨ha₂, hb₂⟩⟩ ↦ ⟨?_, ?_⟩⟩
  · simpa [PlumbingCube.fst_base] using ha (Sum.inl u)
  · simpa [PlumbingCube.fst_base, PlumbingCube.fst_directions, cubeIndicator_apply] using
      hb (Sum.inl u)
  · simpa [PlumbingCube.snd_base] using ha (Sum.inr u)
  · simpa [PlumbingCube.snd_base, PlumbingCube.snd_directions, cubeIndicator_apply] using
      hb (Sum.inr u)
  · rintro (u | u); · simpa [PlumbingCube.fst_base] using ha₁ u
    simpa [PlumbingCube.snd_base] using ha₂ u
  · rintro (u | u); · simpa [PlumbingCube.fst_base, PlumbingCube.fst_directions,
      cubeIndicator_apply] using hb₁ u
    simpa [PlumbingCube.snd_base, PlumbingCube.snd_directions, cubeIndicator_apply] using hb₂ u

/-- Multiplicative factorization of `weightedCubeEuler` across `PlumbingCube.sumEquiv V₁ V₂`. -/
theorem weightedCubeEuler_rectangleCubes_sum_mul (w₁ : PlumbingCube V₁ → R)
    (w₂ : PlumbingCube V₂ → R) (a b : V₁ ⊕ V₂ → ℤ) :
    weightedCubeEuler
        (fun c ↦ w₁ (PlumbingCube.sumEquiv V₁ V₂ c).1 * w₂ (PlumbingCube.sumEquiv V₁ V₂ c).2)
        (rectangleCubes a b) =
      weightedCubeEuler w₁ (rectangleCubes (a ∘ Sum.inl) (b ∘ Sum.inl)) *
        weightedCubeEuler w₂ (rectangleCubes (a ∘ Sum.inr) (b ∘ Sum.inr)) := by
  rw [rectangleCubes_sum, weightedCubeEuler_def, Finset.sum_map, Finset.sum_product,
    weightedCubeEuler_def, weightedCubeEuler_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
  simp only [Equiv.toEmbedding_apply, PlumbingCube.sumEquiv_symm_apply,
    PlumbingCube.sumEquiv_apply, PlumbingCube.fst_prod, PlumbingCube.snd_prod,
    PlumbingCube.dimension_prod, pow_add]; ring

/-- Multiplicative factorization of `nemethiRectEuler` across `PlumbingCube.sumEquiv V₁ V₂`. -/
theorem nemethiRectEuler_sum_mul (w₁ : PlumbingCube V₁ → R) (w₂ : PlumbingCube V₂ → R)
    (a b : V₁ ⊕ V₂ → ℤ) : nemethiRectEuler (fun c ↦
        w₁ (PlumbingCube.sumEquiv V₁ V₂ c).1 * w₂ (PlumbingCube.sumEquiv V₁ V₂ c).2) a b =
      -nemethiRectEuler w₁ (a ∘ Sum.inl) (b ∘ Sum.inl) *
        nemethiRectEuler w₂ (a ∘ Sum.inr) (b ∘ Sum.inr) := by
  simp only [nemethiRectEuler_eq_neg_weightedCubeEuler, weightedCubeEuler_rectangleCubes_sum_mul]
  ring

/-- Additive splitting of `weightedCubeEuler` on $a \le b$ across `PlumbingCube.sumEquiv V₁ V₂`. -/
theorem weightedCubeEuler_rectangleCubes_sum_add (w₁ : PlumbingCube V₁ → R)
    (w₂ : PlumbingCube V₂ → R) {a b : V₁ ⊕ V₂ → ℤ} (hab : a ≤ b) :
    weightedCubeEuler
        (fun c ↦ w₁ (PlumbingCube.sumEquiv V₁ V₂ c).1 + w₂ (PlumbingCube.sumEquiv V₁ V₂ c).2)
        (rectangleCubes a b) =
      weightedCubeEuler w₁ (rectangleCubes (a ∘ Sum.inl) (b ∘ Sum.inl)) +
        weightedCubeEuler w₂ (rectangleCubes (a ∘ Sum.inr) (b ∘ Sum.inr)) := by
  change weightedCubeEuler ((fun c ↦ w₁ (PlumbingCube.sumEquiv V₁ V₂ c).1) +
    fun c ↦ w₂ (PlumbingCube.sumEquiv V₁ V₂ c).2) (rectangleCubes a b) = _
  have hinr : (a ∘ Sum.inr) ≤ (b ∘ Sum.inr) := fun u ↦ hab (Sum.inr u)
  have hinl : (a ∘ Sum.inl) ≤ (b ∘ Sum.inl) := fun u ↦ hab (Sum.inl u)
  rw [weightedCubeEuler_add,
    show (fun c : PlumbingCube (V₁ ⊕ V₂) ↦ w₁ (PlumbingCube.sumEquiv V₁ V₂ c).1) = fun c ↦
      w₁ (PlumbingCube.sumEquiv V₁ V₂ c).1 * (fun _ ↦ (1 : R)) (PlumbingCube.sumEquiv V₁ V₂ c).2
      by ext; simp,
    show (fun c : PlumbingCube (V₁ ⊕ V₂) ↦ w₂ (PlumbingCube.sumEquiv V₁ V₂ c).2) = fun c ↦
      (fun _ ↦ (1 : R)) (PlumbingCube.sumEquiv V₁ V₂ c).1 * w₂ (PlumbingCube.sumEquiv V₁ V₂ c).2
      by ext; simp,
    weightedCubeEuler_rectangleCubes_sum_mul w₁ (fun _ ↦ (1 : R)) a b,
    weightedCubeEuler_rectangleCubes_sum_mul (fun _ ↦ (1 : R)) w₂ a b,
    weightedCubeEuler_rectangleCubes_const 1 hinr, weightedCubeEuler_rectangleCubes_const 1 hinl,
    mul_one, one_mul]
end DisjointUnionSplitting

/-! ### Hyperplane Mayer–Vietoris slicing, codimension-$1$ slice lifts, and boundary cancellation -/
section SliceLifts
variable {V R : Type*} [DecidableEq V]
/-- Hyperplane vector lift $\iota_{v, d} : \mathbb{Z}^{V \setminus \{v\}} \to \mathbb{Z}^V$. -/
def sliceVecLift (v : V) (d : ℤ) (x' : {u : V // u ≠ v} → ℤ) : V → ℤ :=
  fun u ↦ if h : u = v then d else x' ⟨u, h⟩

/-- Defining formula for `TauCeti.sliceVecLift`. -/
theorem sliceVecLift_def (v : V) (d : ℤ) (x' : {u : V // u ≠ v} → ℤ) :
    sliceVecLift v d x' = fun u ↦ if h : u = v then d else x' ⟨u, h⟩ := rfl

/-- Evaluating `sliceVecLift v d x'` at the sliced coordinate $v$ returns $d$. -/
@[simp, grind =] theorem sliceVecLift_self (v : V) (d : ℤ) (x' : {u : V // u ≠ v} → ℤ) :
    sliceVecLift v d x' v = d := by simp [sliceVecLift_def]

/-- Evaluating `sliceVecLift v d x'` at any coordinate $u \neq v$ returns `x' ⟨u, hu⟩`. -/
@[simp, grind =] theorem sliceVecLift_of_ne (v : V) (d : ℤ) (x' : {u : V // u ≠ v} → ℤ)
    {u : V} (hu : u ≠ v) : sliceVecLift v d x' u = x' ⟨u, hu⟩ := by simp [sliceVecLift_def, hu]

private lemma sliceVecLift_restrict {v : V} {d : ℤ} {x : V → ℤ} (hx : x v = d) :
    sliceVecLift v d (fun u : {u : V // u ≠ v} ↦ x u.1) = x := by
  ext u; rcases eq_or_ne u v with rfl | huv <;> simp [*]

/-- Hyperplane cube lift $\widehat{\iota}_{v, d}$ into $\{x \in \mathbb{Z}^V \mid x_v = d\}$. -/
def sliceCubeLift (v : V) (d : ℤ) (c' : PlumbingCube {u : V // u ≠ v}) : PlumbingCube V :=
  ⟨sliceVecLift v d c'.base, c'.directions.map ⟨Subtype.val, Subtype.val_injective⟩⟩

/-- Defining formula for `TauCeti.sliceCubeLift`. -/
theorem sliceCubeLift_def (v : V) (d : ℤ) (c' : PlumbingCube {u : V // u ≠ v}) :
    sliceCubeLift v d c' = ⟨sliceVecLift v d c'.base,
      c'.directions.map ⟨Subtype.val, Subtype.val_injective⟩⟩ := rfl

/-- The base vertex of `sliceCubeLift v d c'` is `sliceVecLift v d c'.base`. -/
@[simp, grind =] theorem sliceCubeLift_base (v : V) (d : ℤ) (c' : PlumbingCube {u : V // u ≠ v}) :
    (sliceCubeLift v d c').base = sliceVecLift v d c'.base := rfl

/-- The direction set of `sliceCubeLift v d c'` is the subtype image of `c'.directions`. -/
@[simp, grind =] theorem sliceCubeLift_directions (v : V) (d : ℤ)
    (c' : PlumbingCube {u : V // u ≠ v}) : (sliceCubeLift v d c').directions =
      c'.directions.map ⟨Subtype.val, Subtype.val_injective⟩ := rfl

/-- Lifting a cube into a coordinate hyperplane preserves its cubical dimension. -/
@[simp] theorem dimension_sliceCubeLift (v : V) (d : ℤ) (c' : PlumbingCube {u : V // u ≠ v}) :
    (sliceCubeLift v d c').dimension = c'.dimension := Finset.card_map _

private lemma sliceCubeLift_injective (v : V) (d : ℤ) :
    Function.Injective (sliceCubeLift v d) := fun c₁ c₂ h ↦ by
  refine PlumbingCube.ext (funext fun u ↦ ?_)
    (Finset.map_injective _ (congrArg PlumbingCube.directions h))
  simpa [sliceCubeLift_base, sliceVecLift_of_ne v d _ u.2] using
    congr_fun (congrArg PlumbingCube.base h) u.1

/-- Restricted cube weight $w|_{x_v = d}(c') = w(\widehat{\iota}_{v, d}(c'))$. -/
def sliceCubeWeight (v : V) (d : ℤ) (w : PlumbingCube V → R)
    (c' : PlumbingCube {u : V // u ≠ v}) : R := w (sliceCubeLift v d c')

/-- Defining formula for `TauCeti.sliceCubeWeight`. -/
@[simp, grind =] theorem sliceCubeWeight_apply (v : V) (d : ℤ) (w : PlumbingCube V → R)
    (c' : PlumbingCube {u : V // u ≠ v}) :
    sliceCubeWeight v d w c' = w (sliceCubeLift v d c') := rfl
end SliceLifts

section HyperplaneSlicing
variable {V R : Type*} [CommRing R] [Fintype V] [DecidableEq V]
/-- Intersection $\mathcal{Q}([a, b[v \mapsto d]]) \cap \mathcal{Q}([a[v \mapsto d], b]) =
\mathcal{Q}([a[v \mapsto d], b[v \mapsto d]])$ for $a_v \le d \le b_v$. -/
theorem rectangleCubes_inter_update_eq {a b : V → ℤ} {v : V} {d : ℤ}
    (had : a v ≤ d) (hdb : d ≤ b v) :
    rectangleCubes a (Function.update b v d) ∩ rectangleCubes (Function.update a v d) b =
      rectangleCubes (Function.update a v d) (Function.update b v d) := by
  ext c; simp only [Finset.mem_inter, mem_rectangleCubes]
  refine ⟨fun ⟨⟨_, hb'⟩, ⟨ha', _⟩⟩ ↦ ⟨ha', hb'⟩,
    fun ⟨ha', hb'⟩ ↦ ⟨⟨Pi.le_def.mpr ?_, hb'⟩, ⟨ha', Pi.le_def.mpr ?_⟩⟩⟩ <;>
    (intro u; rcases eq_or_ne u v with rfl | huv)
  · exact had.trans (by simpa using ha' u)
  · simpa [Function.update_of_ne huv] using ha' u
  · exact (by simpa using hb' u : _ ≤ d).trans hdb
  · simpa [Function.update_of_ne huv] using hb' u

/-- Union decomposition $\mathcal{Q}([a, b]) = \mathcal{Q}([a, b[v \mapsto d]]) \cup
\mathcal{Q}([a[v \mapsto d], b])$ for $a_v \le d \le b_v$. -/
theorem rectangleCubes_eq_union_update {a b : V → ℤ} {v : V} {d : ℤ}
    (had : a v ≤ d) (hdb : d ≤ b v) : rectangleCubes a b =
      rectangleCubes a (Function.update b v d) ∪ rectangleCubes (Function.update a v d) b := by
  ext c; simp only [Finset.mem_union, mem_rectangleCubes]
  refine ⟨fun ⟨ha, hb⟩ ↦ ?_, fun h ↦ ?_⟩
  · by_cases hlt : c.base v < d
    · left; refine ⟨ha, fun u ↦ ?_⟩; rcases eq_or_ne u v with rfl | huv
      · simp only [Function.update_self, Pi.add_apply, cubeIndicator_apply]; split_ifs <;> omega
      · simpa [Function.update_of_ne huv] using hb u
    · right; refine ⟨fun u ↦ ?_, hb⟩; rcases eq_or_ne u v with rfl | huv
      · simp only [Function.update_self]; omega
      · simpa [Function.update_of_ne huv] using ha u
  · rcases h with ⟨ha, hb'⟩ | ⟨ha', hb⟩
    · refine ⟨ha, fun u ↦ ?_⟩; rcases eq_or_ne u v with rfl | huv
      · exact (by simpa using hb' u : _ ≤ d).trans hdb
      · simpa [Function.update_of_ne huv] using hb' u
    · refine ⟨fun u ↦ ?_, hb⟩; rcases eq_or_ne u v with rfl | huv
      · exact had.trans (by simpa using ha' u)
      · simpa [Function.update_of_ne huv] using ha' u

/-- For $a_v \le d \le b_v$, $c \in \mathcal{Q}([a[v \mapsto d], b[v \mapsto d]])$ iff
$c \in \mathcal{Q}([a, b])$, $c.\mathrm{base}_v = d$, and $v \notin c.\mathrm{directions}$. -/
theorem mem_rectangleCubes_update_same_iff {a b : V → ℤ} {v : V} {d : ℤ}
    (had : a v ≤ d) (hdb : d ≤ b v) {c : PlumbingCube V} :
    c ∈ rectangleCubes (Function.update a v d) (Function.update b v d) ↔
      c ∈ rectangleCubes a b ∧ c.base v = d ∧ v ∉ c.directions := by
  rw [← rectangleCubes_inter_update_eq had hdb, Finset.mem_inter, mem_rectangleCubes,
    mem_rectangleCubes, mem_rectangleCubes]; constructor
  · rintro ⟨⟨ha, hb'⟩, ⟨ha', hb⟩⟩
    have h1 : d ≤ c.base v := by simpa using ha' v
    have h2 : c.base v + cubeIndicator c.directions v ≤ d := by simpa using hb' v
    have h0 := cubeIndicator_nonneg c.directions v; have hcv : c.base v = d := by omega
    refine ⟨⟨ha, hb⟩, hcv, fun hv ↦ ?_⟩
    simp only [hcv, cubeIndicator_apply, hv, ↓reduceIte] at h2; omega
  · rintro ⟨⟨ha, hb⟩, hcv, hvnot⟩
    refine ⟨⟨ha, Pi.le_def.mpr ?_⟩, ⟨Pi.le_def.mpr ?_, hb⟩⟩ <;>
      (intro u; rcases eq_or_ne u v with rfl | huv)
    · simp [hcv, cubeIndicator_apply, hvnot]
    · simpa [Function.update_of_ne huv] using hb u
    · simp [hcv]
    · simpa [Function.update_of_ne huv] using ha u

/-- Hyperplane Mayer–Vietoris slicing for `weightedCubeEuler` when $a_v \le d \le b_v$. -/
theorem weightedCubeEuler_rectangleCubes_slice (w : PlumbingCube V → R) {a b : V → ℤ} {v : V}
    {d : ℤ} (had : a v ≤ d) (hdb : d ≤ b v) : weightedCubeEuler w (rectangleCubes a b) =
      weightedCubeEuler w (rectangleCubes a (Function.update b v d)) +
        weightedCubeEuler w (rectangleCubes (Function.update a v d) b) -
        weightedCubeEuler w (rectangleCubes (Function.update a v d) (Function.update b v d)) := by
  rw [rectangleCubes_eq_union_update had hdb, weightedCubeEuler_union,
    rectangleCubes_inter_update_eq had hdb]

/-- Hyperplane Mayer–Vietoris slicing for `nemethiRectEuler` when $a_v \le d \le b_v$. -/
theorem nemethiRectEuler_eq_add_sub_update (w : PlumbingCube V → R) {a b : V → ℤ} {v : V}
    {d : ℤ} (had : a v ≤ d) (hdb : d ≤ b v) : nemethiRectEuler w a b =
      nemethiRectEuler w a (Function.update b v d) + nemethiRectEuler w (Function.update a v d) b -
        nemethiRectEuler w (Function.update a v d) (Function.update b v d) := by
  simp only [nemethiRectEuler_eq_neg_weightedCubeEuler,
    weightedCubeEuler_rectangleCubes_slice w had hdb]; ring

private lemma map_sliceCubeLift_rectangleCubes {a b : V → ℤ} {v : V} {d : ℤ}
    (ha : a v = d) (hb : b v = d) :
    (rectangleCubes (fun u : {u : V // u ≠ v} ↦ a u.1) (fun u ↦ b u.1)).map
      ⟨sliceCubeLift v d, sliceCubeLift_injective v d⟩ = rectangleCubes a b := by
  ext c; simp only [Finset.mem_map, Function.Embedding.coeFn_mk,
    mem_rectangleCubes_iff_inDomain_Icc, PlumbingCube.inDomain_Icc_iff_base_le_and_mem_directions]
  constructor
  · rintro ⟨c', ⟨ha', hb', hdirs'⟩, rfl⟩; refine ⟨fun u ↦ ?_, fun u ↦ ?_, fun u hu ↦ ?_⟩
    · rcases eq_or_ne u v with rfl | huv
      · rw [sliceCubeLift_base, sliceVecLift_self, ha]
      · simpa only [sliceCubeLift_base, sliceVecLift_of_ne v d c'.base huv] using ha' ⟨u, huv⟩
    · rcases eq_or_ne u v with rfl | huv
      · rw [sliceCubeLift_base, sliceVecLift_self, hb]
      · simpa only [sliceCubeLift_base, sliceVecLift_of_ne v d c'.base huv] using hb' ⟨u, huv⟩
    · rcases Finset.mem_map.mp (sliceCubeLift_directions v d c' ▸ hu) with ⟨u', hu', rfl⟩
      simpa only [Function.Embedding.coeFn_mk, sliceCubeLift_base,
        sliceVecLift_of_ne v d c'.base u'.2] using hdirs' u' hu'
  · rintro ⟨ha_le, hb_le, hdirs⟩
    have hcv : c.base v = d := le_antisymm (hb ▸ hb_le v) (ha ▸ ha_le v)
    have hvnot : v ∉ c.directions := fun hv ↦ by have h1 := hdirs v hv; omega
    refine ⟨⟨fun u ↦ c.base u.1, c.directions.subtype (· ≠ v)⟩,
      ⟨fun u ↦ ha_le u.1, fun u ↦ hb_le u.1, fun u hu ↦ hdirs u.1 (Finset.mem_subtype.mp hu)⟩,
      PlumbingCube.ext (sliceVecLift_restrict hcv) (Finset.ext fun u ↦ ?_)⟩
    simp only [sliceCubeLift_directions, Finset.mem_map, Finset.mem_subtype,
      Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨u', hu', hval⟩ ↦ hval ▸ hu', fun hu ↦ ⟨⟨u, fun huv ↦ hvnot (huv ▸ hu)⟩, hu, rfl⟩⟩

/-- Codimension-$1$ slice reduction for `weightedCubeEuler` when $a_v = d$ and $b_v = d$. -/
theorem weightedCubeEuler_rectangleCubes_eq_slice (w : PlumbingCube V → R) {a b : V → ℤ} {v : V}
    {d : ℤ} (ha : a v = d) (hb : b v = d) : weightedCubeEuler w (rectangleCubes a b) =
      weightedCubeEuler (sliceCubeWeight v d w)
        (rectangleCubes (fun u ↦ a u.1) (fun u ↦ b u.1)) := by
  rw [weightedCubeEuler_def, ← map_sliceCubeLift_rectangleCubes ha hb, Finset.sum_map,
    weightedCubeEuler_def]
  exact Finset.sum_congr rfl fun c' _ ↦ by simp

/-- Codimension-$1$ slice reduction for `nemethiRectEuler` when $a_v = d$ and $b_v = d$. -/
theorem nemethiRectEuler_eq_slice (w : PlumbingCube V → R) {a b : V → ℤ} {v : V} {d : ℤ}
    (ha : a v = d) (hb : b v = d) : nemethiRectEuler w a b =
      nemethiRectEuler (sliceCubeWeight v d w) (fun u ↦ a u.1) (fun u ↦ b u.1) := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    weightedCubeEuler_rectangleCubes_eq_slice w ha hb]

/-- Codimension-$1$ slice reduction for `weightedCubeEuler` on updated endpoints. -/
theorem weightedCubeEuler_rectangleCubes_update_same (w : PlumbingCube V → R) (a b : V → ℤ) (v : V)
    (d : ℤ) :
    weightedCubeEuler w (rectangleCubes (Function.update a v d) (Function.update b v d)) =
      weightedCubeEuler (sliceCubeWeight v d w)
        (rectangleCubes (fun u ↦ a u.1) (fun u ↦ b u.1)) := by
  have hupd : ∀ y : V → ℤ, (fun u : {u : V // u ≠ v} ↦ Function.update y v d u.1) = fun u ↦ y u.1
      := fun y ↦ funext fun u ↦ Function.update_of_ne u.2 d y
  rw [weightedCubeEuler_rectangleCubes_eq_slice w (Function.update_self v d a)
    (Function.update_self v d b), hupd a, hupd b]

/-- Codimension-$1$ slice reduction for `nemethiRectEuler` on updated endpoints. -/
theorem nemethiRectEuler_update_same (w : PlumbingCube V → R) (a b : V → ℤ) (v : V) (d : ℤ) :
    nemethiRectEuler w (Function.update a v d) (Function.update b v d) =
      nemethiRectEuler (sliceCubeWeight v d w) (fun u ↦ a u.1) (fun u ↦ b u.1) := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    weightedCubeEuler_rectangleCubes_update_same]

/-- Full-rectangle boundary cancellation for `nemethiRectEuler` on nonempty $V$ and $a \le b$. -/
theorem nemethiRectEuler_eq_sum_Icc_sub_one_sub [Nonempty V] (w : PlumbingCube V → R)
    {a b : V → ℤ} (hab : a ≤ b) (hbdy : ∀ x ∈ Finset.Icc a b, x ≠ b → ¬ x ≤ b - 1 →
      ∃ u : V, IsDirInvariantAt w x (allowedCubeDirs b x) u) :
    nemethiRectEuler w a b = (∑ x ∈ Finset.Icc a (b - 1), localAltCubeWeight w x) - w ⟨b, ∅⟩ := by
  rw [nemethiRectEuler_eq_sum_Icc, ← Finset.add_sum_erase _ _ (Finset.mem_Icc.mpr ⟨hab, le_rfl⟩)]
  have htop : allowedCubeDirs b b = ∅ := (allowedCubeDirs_eq_empty_iff_of_le le_rfl).mpr rfl
  have hsub : Finset.Icc a (b - 1) ⊆ (Finset.Icc a b).erase b := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx; rw [Finset.mem_erase, Finset.mem_Icc]
    refine ⟨fun hxb ↦ ?_, hx.1, Pi.le_def.mpr fun u ↦ by
      have h1 := hx.2 u; simp only [Pi.sub_apply, Pi.one_apply] at h1; omega⟩
    obtain ⟨u₀⟩ := ‹Nonempty V›; have h1 := hx.2 u₀
    simp only [hxb, Pi.sub_apply, Pi.one_apply] at h1; omega
  rw [htop, ← Finset.sum_subset hsub fun x hx hnot ↦ by
      rcases Finset.mem_erase.mp hx with ⟨hne, hxIcc⟩
      rcases hbdy x hxIcc hne (fun hle ↦
        hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hxIcc).1, hle⟩)) with ⟨u, hu⟩
      exact sum_powerset_neg_one_pow_succ_eq_zero_of_isDirInvariantAt hu]
  have hcongr : ∑ x ∈ Finset.Icc a (b - 1),
      ∑ I ∈ (allowedCubeDirs b x).powerset, (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩ =
      ∑ x ∈ Finset.Icc a (b - 1), localAltCubeWeight w x := Finset.sum_congr rfl fun x hx ↦ by
    rw [allowedCubeDirs_eq_univ_of_le_sub_one (Finset.mem_Icc.mp hx).2, Finset.powerset_univ,
      localAltCubeWeight_def]
  rw [hcongr]; simp; ring

/-- Full-rectangle boundary cancellation for `weightedCubeEuler` on nonempty $V$ and $a \le b$. -/
theorem weightedCubeEuler_rectangleCubes_eq_sub_sum_Icc_sub_one [Nonempty V]
    (w : PlumbingCube V → R) {a b : V → ℤ} (hab : a ≤ b)
    (hbdy : ∀ x ∈ Finset.Icc a b, x ≠ b → ¬ x ≤ b - 1 →
      ∃ u : V, IsDirInvariantAt w x (allowedCubeDirs b x) u) :
    weightedCubeEuler w (rectangleCubes a b) =
      w ⟨b, ∅⟩ - ∑ x ∈ Finset.Icc a (b - 1), localAltCubeWeight w x := by
  have h := congrArg Neg.neg (nemethiRectEuler_eq_sum_Icc_sub_one_sub w hab hbdy)
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, neg_neg] at h; rw [h]; ring

/-- Unconditional $1$-dimensional boundary cancellation for `nemethiRectEuler` when $a \le b$. -/
theorem nemethiRectEuler_eq_sum_Icc_sub_one_sub_of_unique [Unique V] (w : PlumbingCube V → R)
    {a b : V → ℤ} (hab : a ≤ b) :
    nemethiRectEuler w a b = (∑ x ∈ Finset.Icc a (b - 1), localAltCubeWeight w x) - w ⟨b, ∅⟩ := by
  refine nemethiRectEuler_eq_sum_Icc_sub_one_sub w hab fun x hx hne hnot ↦ (hnot fun u ↦ ?_).elim
  rw [Subsingleton.elim u default]
  have hxle : x default ≤ b default := (Finset.mem_Icc.mp hx).2 default
  have hxne : x default ≠ b default := fun heq ↦
    hne (funext fun u' ↦ by rw [Subsingleton.elim u' default, heq])
  simp only [Pi.sub_apply, Pi.one_apply]; omega

/-- Unconditional $1$-dimensional boundary cancellation for `weightedCubeEuler` when $a \le b$. -/
theorem weightedCubeEuler_rectangleCubes_eq_sub_sum_Icc_sub_one_of_unique [Unique V]
    (w : PlumbingCube V → R) {a b : V → ℤ} (hab : a ≤ b) :
    weightedCubeEuler w (rectangleCubes a b) =
      w ⟨b, ∅⟩ - ∑ x ∈ Finset.Icc a (b - 1), localAltCubeWeight w x := by
  have h := congrArg Neg.neg (nemethiRectEuler_eq_sum_Icc_sub_one_sub_of_unique w hab)
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, neg_neg] at h; rw [h]; ring

/-- Lower half-rectangle slice difference for `weightedCubeEuler` when $a_v \le d$. -/
theorem weightedCubeEuler_rectangleCubes_update_right_sub (w : PlumbingCube V → R)
    {a b : V → ℤ} {v : V} {d : ℤ} (had : a v ≤ d) :
    weightedCubeEuler w (rectangleCubes a (Function.update b v d)) -
        weightedCubeEuler w (rectangleCubes (Function.update a v d) (Function.update b v d)) =
      ∑ x ∈ (Finset.Icc a (Function.update b v d)).filter (fun x ↦ x v < d),
        ∑ I ∈ (allowedCubeDirs (Function.update b v d) x).powerset, (-1 : R) ^ I.card * w ⟨x, I⟩
    := by
  set b' := Function.update b v d; set a' := Function.update a v d
  rw [weightedCubeEuler_rectangleCubes_eq_sum_Icc w a b',
    weightedCubeEuler_rectangleCubes_eq_sum_Icc w a' b',
    ← Finset.sum_filter_add_sum_filter_not (Finset.Icc a b') (fun x ↦ x v < d)]
  suffices h : (Finset.Icc a b').filter (fun x ↦ ¬ x v < d) = Finset.Icc a' b' by
    rw [h, add_sub_cancel_right]
  ext x; simp only [Finset.mem_filter, Finset.mem_Icc, not_lt]
  refine ⟨fun ⟨⟨ha_le, hb_le⟩, hdx⟩ ↦ ⟨Pi.le_def.mpr ?_, hb_le⟩,
    fun ⟨ha'_le, hb_le⟩ ↦ ⟨⟨Pi.le_def.mpr ?_, hb_le⟩, by simpa [a'] using ha'_le v⟩⟩ <;>
    (intro u; rcases eq_or_ne u v with rfl | huv)
  · simpa [a'] using hdx
  · simpa [a', Function.update_of_ne huv] using ha_le u
  · exact had.trans (by simpa [a'] using ha'_le u)
  · simpa [a', Function.update_of_ne huv] using ha'_le u

/-- Lower half-rectangle slice difference for `nemethiRectEuler` when $a_v \le d$. -/
theorem nemethiRectEuler_update_right_sub_eq_sum_filter (w : PlumbingCube V → R)
    {a b : V → ℤ} {v : V} {d : ℤ} (had : a v ≤ d) :
    nemethiRectEuler w a (Function.update b v d) -
        nemethiRectEuler w (Function.update a v d) (Function.update b v d) =
      ∑ x ∈ (Finset.Icc a (Function.update b v d)).filter (fun x ↦ x v < d),
        ∑ I ∈ (allowedCubeDirs (Function.update b v d) x).powerset,
          (-1 : R) ^ (I.card + 1) * w ⟨x, I⟩ := by
  rw [nemethiRectEuler_eq_neg_weightedCubeEuler, nemethiRectEuler_eq_neg_weightedCubeEuler,
    neg_sub_neg, ← neg_sub, weightedCubeEuler_rectangleCubes_update_right_sub (b := b) w had,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun I _ ↦ by rw [pow_succ]; ring

/-- Half-rectangle boundary cancellation for `nemethiRectEuler` when $a_v \le d$. -/
theorem nemethiRectEuler_update_right_sub_eq_sum_localAltCubeWeight (w : PlumbingCube V → R)
    {a b : V → ℤ} {v : V} {d : ℤ} (had : a v ≤ d)
    (hbdy : ∀ x ∈ Finset.Icc a (Function.update b v d), x v < d →
      ¬ x ≤ Function.update b v d - 1 →
      ∃ u : V, IsDirInvariantAt w x (allowedCubeDirs (Function.update b v d) x) u) :
    nemethiRectEuler w a (Function.update b v d) -
        nemethiRectEuler w (Function.update a v d) (Function.update b v d) =
      ∑ x ∈ Finset.Icc a (Function.update b v d - 1), localAltCubeWeight w x := by
  set b' := Function.update b v d; rw [nemethiRectEuler_update_right_sub_eq_sum_filter w had]
  have hsub : Finset.Icc a (b' - 1) ⊆ (Finset.Icc a b').filter (fun x ↦ x v < d) := fun x hx ↦ by
    rw [Finset.mem_Icc] at hx; rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hx.1, Pi.le_def.mpr fun u ↦ by
      have h1 := hx.2 u; simp only [Pi.sub_apply, Pi.one_apply] at h1; omega⟩, ?_⟩
    have h1 := hx.2 v; simp only [b', Pi.sub_apply, Pi.one_apply, Function.update_self] at h1; omega
  rw [← Finset.sum_subset hsub fun x hx hnot ↦ by
    rw [Finset.mem_filter] at hx
    rcases hbdy x hx.1 hx.2 (fun hle ↦
      hnot (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hx.1).1, hle⟩)) with ⟨u, hu⟩
    exact sum_powerset_neg_one_pow_succ_eq_zero_of_isDirInvariantAt hu]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [allowedCubeDirs_eq_univ_of_le_sub_one (Finset.mem_Icc.mp hx).2, Finset.powerset_univ,
    localAltCubeWeight_def]

/-- Half-rectangle boundary cancellation for `weightedCubeEuler` when $a_v \le d$. -/
theorem weightedCubeEuler_rectangleCubes_update_right_sub_eq_neg_sum_localAltCubeWeight
    (w : PlumbingCube V → R) {a b : V → ℤ} {v : V} {d : ℤ} (had : a v ≤ d)
    (hbdy : ∀ x ∈ Finset.Icc a (Function.update b v d), x v < d →
      ¬ x ≤ Function.update b v d - 1 →
      ∃ u : V, IsDirInvariantAt w x (allowedCubeDirs (Function.update b v d) x) u) :
    weightedCubeEuler w (rectangleCubes a (Function.update b v d)) -
        weightedCubeEuler w (rectangleCubes (Function.update a v d) (Function.update b v d)) =
      -∑ x ∈ Finset.Icc a (Function.update b v d - 1), localAltCubeWeight w x := by
  have h := congrArg Neg.neg
    (nemethiRectEuler_update_right_sub_eq_sum_localAltCubeWeight w had hbdy)
  simpa only [nemethiRectEuler_eq_neg_weightedCubeEuler, neg_sub_neg, neg_sub] using h

/-- Reflection duality for the upper half-rectangle Euler difference across $K \in \mathbb{Z}^V$. -/
theorem nemethiRectEuler_update_left_sub_eq_reflectAcross (w : PlumbingCube V → R)
    (K a b : V → ℤ) (v : V) (d : ℤ) :
    nemethiRectEuler w (Function.update a v d) b -
        nemethiRectEuler w (Function.update a v d) (Function.update b v d) =
      nemethiRectEuler (fun c ↦ w (PlumbingCube.reflectAcross K c))
          (K - b) (Function.update (K - a) v (K v - d)) -
        nemethiRectEuler (fun c ↦ w (PlumbingCube.reflectAcross K c))
          (Function.update (K - b) v (K v - d)) (Function.update (K - a) v (K v - d)) := by
  have hupdate_sub : ∀ y : V → ℤ, Function.update (K - y) v (K v - d) = K - Function.update y v d
      := fun y ↦ by ext u; rcases eq_or_ne u v with rfl | huv <;> simp [*]
  rw [hupdate_sub a, hupdate_sub b, ← nemethiRectEuler_reflectAcross,
    ← nemethiRectEuler_reflectAcross, sub_sub_cancel, sub_sub_cancel, sub_sub_cancel]
end HyperplaneSlicing

/-! ### Two-vertex non-vacuity and non-tautology witnesses on `Fin 2` -/
section Examples
/-- Non-vacuity witness: on $\{0, 1\}$, $(0, \{0, 1\})$ belongs to `rectangleCubes 0 1`. -/
theorem exists_mem_rectangleCubes_fin_two :
    ∃ c : PlumbingCube (Fin 2), c ∈ rectangleCubes (0 : Fin 2 → ℤ) 1 :=
  ⟨⟨0, Finset.univ⟩, mem_rectangleCubes.mpr ⟨le_rfl, fun _ ↦ by simp [cubeIndicator_apply]⟩⟩

/-- Non-tautology witness: on $\{0, 1\}$, $(0, \{0\})$ does not belong to `rectangleCubes 0 E₁`. -/
theorem exists_notMem_rectangleCubes_fin_two :
    ∃ c : PlumbingCube (Fin 2), c ∉ rectangleCubes (0 : Fin 2 → ℤ) (Pi.single 1 1) :=
  ⟨⟨0, {0}⟩, fun hc ↦ by simpa [cubeIndicator_apply] using (mem_rectangleCubes.mp hc).2 0⟩

/-- Non-vacuity witness: on $\{0, 1\}$, $c \mapsto c.\mathrm{base}_1 + \mathbf{1}_{1 \in I}$
satisfies `IsDirInvariantAt` along $0$ on $\{0, 1\}$ at the origin. -/
theorem exists_isDirInvariantAt_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ, IsDirInvariantAt w 0 Finset.univ 0 :=
  ⟨fun c ↦ c.base 1 + if (1 : Fin 2) ∈ c.directions then 1 else 0, Finset.mem_univ 0,
    fun I _ _ ↦ by simp [Finset.mem_insert, (by decide : (1 : Fin 2) ≠ 0)]⟩

/-- Non-tautology witness: on $\{0, 1\}$, the $A_2$ Cartan `plumbingCubeWeight` fails
`IsDirInvariantAt` along $0$ at the origin. -/
theorem exists_not_isDirInvariantAt_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ, ¬ IsDirInvariantAt w 0 Finset.univ 0 := by
  refine ⟨plumbingCubeWeight a2Plumbing.intersectionMatrix 0, fun h ↦ ?_⟩
  have hIk : IsCharacteristicCovector a2Plumbing.intersectionMatrix 0 :=
    ⟨a2Plumbing.intersectionMatrix_isSymm, fun u ↦ by
      rw [a2Plumbing_intersectionMatrix]; fin_cases u <;> exact ⟨-1, rfl⟩⟩
  have h0 : plumbingCubeWeight a2Plumbing.intersectionMatrix 0 ⟨0, ∅⟩ = 0 := by
    rw [plumbingCubeWeight_empty, plumbingVertexWeight_zero]
  let e₀ : Fin 2 → ℤ := (0 : Fin 2 → ℤ) + cubeIndicator {0}
  have h2 := hIk.two_mul_plumbingVertexWeight e₀
  rw [show -((∑ u : Fin 2, ∑ v : Fin 2, e₀ u * a2Plumbing.intersectionMatrix u v * e₀ v) +
      ∑ u : Fin 2, (0 : Fin 2 → ℤ) u * e₀ u) = 2 by
    simp [a2Plumbing_intersectionMatrix, e₀, cubeIndicator_apply]] at h2
  have hle1 : plumbingVertexWeight a2Plumbing.intersectionMatrix 0 e₀ ≤
      plumbingCubeWeight a2Plumbing.intersectionMatrix 0 ⟨0, {0}⟩ :=
    le_plumbingCubeWeight_of_subset a2Plumbing.intersectionMatrix 0 ⟨0, {0}⟩ Finset.Subset.rfl
  have heq := h.2 ∅ (Finset.empty_subset _) (Finset.notMem_empty 0)
  rw [show insert (0 : Fin 2) (∅ : Finset (Fin 2)) = {0} by ext; simp] at heq; omega

/-- Non-vacuity witness: on $\{0, 1\}$, $c \mapsto \mathbf{1}_{I = \{0, 1\}}$ has nonzero
`localAltCubeWeight` at the origin. -/
theorem exists_localAltCubeWeight_ne_zero_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ, localAltCubeWeight w 0 ≠ 0 :=
  ⟨fun c ↦ if c.directions = Finset.univ then 1 else 0, by
    rw [localAltCubeWeight_def, Finset.sum_eq_single (Finset.univ : Finset (Fin 2))] <;>
      simp (config := { contextual := true })⟩

/-- Non-vacuity witness: weight $1$ on $[0, \mathbf{1}]$ has nonzero `weightedCubeEuler`. -/
theorem exists_weightedCubeEuler_rectangleCubes_ne_zero_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ, weightedCubeEuler w (rectangleCubes (0 : Fin 2 → ℤ) 1) ≠ 0 :=
  ⟨fun _ ↦ 1, by rw [weightedCubeEuler_rectangleCubes_const 1
    (show (0 : Fin 2 → ℤ) ≤ 1 from fun _ ↦ zero_le_one)]; omega⟩

/-- Non-vacuity witness: weight $1$ on $[0, \mathbf{1}]$ has nonzero `nemethiRectEuler`. -/
theorem exists_nemethiRectEuler_ne_zero_fin_two :
    ∃ w : PlumbingCube (Fin 2) → ℤ, nemethiRectEuler w (0 : Fin 2 → ℤ) 1 ≠ 0 :=
  ⟨fun _ ↦ 1, by rw [nemethiRectEuler_const 1
    (show (0 : Fin 2 → ℤ) ≤ 1 from fun _ ↦ zero_le_one)]; omega⟩
end Examples

end TauCeti
