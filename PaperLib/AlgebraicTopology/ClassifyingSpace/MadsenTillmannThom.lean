/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.ClassifyingSpace.TangentialStructure
public import PaperLib.AlgebraicTopology.Spectra.SequentialSpectrum
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Madsen–Tillmann Thom Spaces and Shifted Sequential Spectra

Develops the orthonormal normal disk bundles $D(\gamma_{d, n}^\perp) \to V_d(\mathbb{R}^{d+n})$,
pointed Madsen–Tillmann Thom spaces
$\mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta)) =$
$D(\gamma_{d, n}^\perp) / S(\gamma_{d, n}^\perp)$,
radial norm separation of the zero section from $\infty$ in dimension $d = 1$ at level $n = 0$,
adjoint suspension bonding maps $\mathrm{Th}(\gamma_{d, n}^\perp) \to
\Omega \mathrm{Th}(\gamma_{d, n+1}^\perp)$, unshifted sequential Thom spectra
$\mathrm{MT}\theta$, and shifted sequential spectra $\Sigma \mathrm{MT}\theta$ with functorial
morphisms induced by $\mathrm{O}(d)$-equivariant tangential structure maps.

All results in this module are proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `PaperLib.AlgebraicTopology.ClassifyingSpace.OrthonormalNormalDisk`:
  orthogonal-complement unit normal disk bundle over the orthonormal Stiefel manifold
  $V_d(\mathbb{R}^{d+n})$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.IsThomBoundary`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.thomPreSmul`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.MadsenTillmannThomRel`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.madsenTillmannThomSetoid`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.MadsenTillmannThomSpace`:
  quotient presentation of the pointed Madsen–Tillmann Thom space
  $\mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta))$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.thomZeroSectionPoint`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.thomRadialNorm`:
  zero-section inclusion and continuous radial norm functional on
  $\mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta))$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.madsenTillmannAdjointBond`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.madsenTillmannMapLevel`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.pointedSingletonSpace`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.baseMadsenTillmannSpectrum`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.prependPointLevels`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.shiftedMadsenTillmannSpectrum`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.shiftedMadsenTillmannMap`:
  unshifted and shifted Madsen–Tillmann sequential spectra in
  `PaperLib.TopSequentialSpectrum.{u}` and their induced functorial morphisms.

## Main results

- `PaperLib.AlgebraicTopology.ClassifyingSpace.not_joined_thomZeroSectionPoint_basepoint_of_eq_zero`
  and `PaperLib.AlgebraicTopology.ClassifyingSpace.not_joined_thomZeroSectionPoint_one_zero`:
  path-component separation between the zero section and the collapsed boundary basepoint at
  level $n = 0$.
- `PaperLib.AlgebraicTopology.ClassifyingSpace.shiftedMadsenTillmannMap_id`,
  `PaperLib.AlgebraicTopology.ClassifyingSpace.shiftedMadsenTillmannMap_comp`:
  levelwise identity and composition laws for `shiftedMadsenTillmannMap`.

## References

- S. Galatius, I. Madsen, U. Tillmann, and M. Weiss, *The homotopy type of the cobordism category*,
  Acta Math. **202** (2009), no. 2, 195–239.
-/

public section
noncomputable section

open CategoryTheory Matrix Set Topology
open scoped unitInterval ContinuousMap

universe u

namespace PaperLib.AlgebraicTopology.ClassifyingSpace

/-- Unit orthogonal-complement disk over $V_d(\mathbb{R}^{d+n})$: pairs $(A, v)$ with
$A \in V_d(\mathbb{R}^{d+n})$, $A^{\mathsf{T}} v = 0$, and $\|v\|_2 \le 1$. -/
structure OrthonormalNormalDisk (d n : ℕ) : Type where
  /-- Orthonormal $d$-frame in $\mathbb{R}^{d+n}$. -/
  frame : OrthonormalStiefel d n
  /-- Orthogonal normal vector in $\mathbb{R}^{d+n}$. -/
  vec : EuclideanSpace ℝ (Fin (d + n))
  /-- Orthogonality $A^{\mathsf{T}} v = 0$ to the $d$-plane spanned by `frame`. -/
  ortho : frame.1.transpose *ᵥ vec.ofLp = 0
  /-- Unit disk bound $\|v\|_2 \le 1$. -/
  norm_le_one : ‖vec‖ ≤ 1

namespace OrthonormalNormalDisk

/-- Product subspace embedding of `OrthonormalNormalDisk d n`. -/
@[expose] def toProd {d n : ℕ} (p : OrthonormalNormalDisk d n) :
    OrthonormalStiefel d n × EuclideanSpace ℝ (Fin (d + n)) := (p.frame, p.vec)

/-- Injectivity of `OrthonormalNormalDisk.toProd`. -/
theorem toProd_injective {d n : ℕ} : Function.Injective (toProd (d := d) (n := n)) := by
  rintro ⟨f₁, v₁, _, _⟩ ⟨f₂, v₂, _, _⟩ h
  rcases Prod.ext_iff.mp h with ⟨rfl, rfl⟩
  rfl

instance instTopologicalSpace (d n : ℕ) : TopologicalSpace (OrthonormalNormalDisk d n) :=
  TopologicalSpace.induced toProd inferInstance

theorem continuous_frame (d n : ℕ) :
    Continuous (fun p : OrthonormalNormalDisk d n ↦ p.frame) :=
  continuous_fst.comp (continuous_induced_dom (f := toProd))

theorem continuous_vec (d n : ℕ) :
    Continuous (fun p : OrthonormalNormalDisk d n ↦ p.vec) :=
  continuous_snd.comp (continuous_induced_dom (f := toProd))

instance instMulAction (d n : ℕ) : MulAction (OrthogonalGroup d) (OrthonormalNormalDisk d n) where
  smul g p :=
    { frame := g • p.frame
      vec := p.vec
      ortho := by
        have hframe : (g • p.frame).1 = p.frame.1 * (g⁻¹ : OrthogonalGroup d).1 := rfl
        rw [hframe, Matrix.transpose_mul, ← Matrix.mulVec_mulVec, p.ortho, Matrix.mulVec_zero]
      norm_le_one := p.norm_le_one }
  one_smul p := toProd_injective (Prod.ext (one_smul _ p.frame) rfl)
  mul_smul g₁ g₂ p := toProd_injective (Prod.ext (mul_smul g₁ g₂ p.frame) rfl)

@[simp, grind =] theorem smul_frame {d n : ℕ} (g : OrthogonalGroup d)
    (p : OrthonormalNormalDisk d n) : (g • p).frame = g • p.frame := rfl

@[simp, grind =] theorem smul_vec {d n : ℕ} (g : OrthogonalGroup d)
    (p : OrthonormalNormalDisk d n) : (g • p).vec = p.vec := rfl

end OrthonormalNormalDisk

/-- Boundary/basepoint predicate on `PUnit ⊕ (OrthonormalNormalDisk d n × Θ)` selecting `.inl ()`
and the unit sphere bundle $\|v\|_2 = 1$. -/
def IsThomBoundary (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ)
    (x : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) : Prop :=
  match x with
  | .inl _ => True
  | .inr p => ‖p.1.vec‖ = 1

/-- Diagonal $\mathrm{O}(d)$-action on `PUnit ⊕ (OrthonormalNormalDisk d n × Θ)`. -/
def thomPreSmul {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ} (g : OrthogonalGroup d)
    (x : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) :
    PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier) :=
  match x with
  | .inl u => .inl u
  | .inr (p, ϑ) => .inr (g • p, g • ϑ)

private lemma thomPreSmul_one {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (x : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) :
    thomPreSmul (1 : OrthogonalGroup d) x = x := by
  cases x with
  | inl _ => rfl
  | inr p => exact congrArg Sum.inr (Prod.ext (one_smul _ p.1) (one_smul _ p.2))

private lemma thomPreSmul_mul {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (g₁ g₂ : OrthogonalGroup d) (x : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) :
    thomPreSmul (g₁ * g₂) x = thomPreSmul g₁ (thomPreSmul g₂ x) := by
  cases x with
  | inl _ => rfl
  | inr p => exact congrArg Sum.inr (Prod.ext (mul_smul g₁ g₂ p.1) (mul_smul g₁ g₂ p.2))

private lemma isThomBoundary_thomPreSmul {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (g : OrthogonalGroup d) (x : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) :
    IsThomBoundary d Θ n (thomPreSmul g x) ↔ IsThomBoundary d Θ n x := by
  cases x <;> rfl

/-- Equivalence relation on `PUnit ⊕ (OrthonormalNormalDisk d n × Θ)` collapsing the sphere
boundary to $\infty$ and identifying diagonal $\mathrm{O}(d)$-orbits on the interior. -/
def MadsenTillmannThomRel (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ)
    (x y : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) : Prop :=
  (IsThomBoundary d Θ n x ∧ IsThomBoundary d Θ n y) ∨
    ∃ g : OrthogonalGroup d, x = thomPreSmul g y

private lemma equivalence_madsenTillmannThomRel (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    Equivalence (MadsenTillmannThomRel d Θ n) where
  refl x := Or.inr ⟨1, (thomPreSmul_one x).symm⟩
  symm := by
    rintro x y (⟨hx, hy⟩ | ⟨g, rfl⟩)
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr ⟨g⁻¹, by rw [← thomPreSmul_mul, inv_mul_cancel, thomPreSmul_one]⟩
  trans := by
    rintro x y z (⟨hx, hy⟩ | ⟨g₁, rfl⟩) (⟨hy', hz⟩ | ⟨g₂, rfl⟩)
    · exact Or.inl ⟨hx, hz⟩
    · exact Or.inl ⟨hx, (isThomBoundary_thomPreSmul g₂ z).mp hy⟩
    · exact Or.inl ⟨(isThomBoundary_thomPreSmul g₁ y).mpr hy', hz⟩
    · exact Or.inr ⟨g₁ * g₂, (thomPreSmul_mul g₁ g₂ z).symm⟩

/-- Setoid defining the Madsen–Tillmann Thom space $\mathrm{Th}(\gamma_{d, n}^\perp \to B_n)$. -/
def madsenTillmannThomSetoid (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    Setoid (PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier)) :=
  ⟨MadsenTillmannThomRel d Θ n, equivalence_madsenTillmannThomRel d Θ n⟩

/-- Pointed Madsen–Tillmann Thom space $\mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta)) =
D(\gamma_{d, n}^\perp) / S(\gamma_{d, n}^\perp)$ at level $n$. -/
@[expose] def MadsenTillmannThomSpace (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    TauCeti.BasedTopologicalSpace.{u} where
  carrier := Quotient (madsenTillmannThomSetoid d Θ n)
  basepoint := Quotient.mk (madsenTillmannThomSetoid d Θ n) (.inl PUnit.unit)

/-- Zero-section point $[A, \vartheta, 0] \in \mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta))$. -/
@[expose] def thomZeroSectionPoint {d : ℕ} {Θ : TangentialStructure.{u} d} {n : ℕ}
    (A : OrthonormalStiefel d n) (ϑ : Θ.carrier) :
    (MadsenTillmannThomSpace d Θ n).carrier :=
  Quotient.mk (madsenTillmannThomSetoid d Θ n) <| .inr (⟨A, 0, by simp, by simp⟩, ϑ)

/-- Continuous radial norm functional $\mathrm{Th}(\gamma_{d, n}^\perp) \to \mathbb{R}$ sending
$\infty \mapsto 1$ and $[A, \vartheta, v] \mapsto \|v\|_2 \in [0, 1]$. -/
@[expose] def thomRadialNorm (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    C((MadsenTillmannThomSpace d Θ n).carrier, ℝ) where
  toFun := Quotient.lift (Sum.elim (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖p.1.vec‖)) (by
    rintro x y (⟨hx, hy⟩ | ⟨g, rfl⟩)
    · have hx1 : Sum.elim (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖p.1.vec‖) x = 1 := by
        cases x with | inl _ => rfl | inr p => exact hx
      have hy1 : Sum.elim (fun _ ↦ (1 : ℝ)) (fun p ↦ ‖p.1.vec‖) y = 1 := by
        cases y with | inl _ => rfl | inr p => exact hy
      exact hx1.trans hy1.symm
    · cases y <;> rfl)
  continuous_toFun := continuous_quot_lift _ <| continuous_sum_dom.mpr
    ⟨continuous_const, continuous_norm.comp
      ((OrthonormalNormalDisk.continuous_vec d n).comp continuous_fst)⟩

@[simp, grind =] theorem thomRadialNorm_basepoint (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    thomRadialNorm d Θ n (MadsenTillmannThomSpace d Θ n).basepoint = 1 := rfl

@[simp, grind =] theorem thomRadialNorm_zeroSectionPoint {d : ℕ} {Θ : TangentialStructure.{u} d}
    {n : ℕ} (A : OrthonormalStiefel d n) (ϑ : Θ.carrier) :
    thomRadialNorm d Θ n (thomZeroSectionPoint A ϑ) = 0 := by
  change ‖(0 : EuclideanSpace ℝ (Fin (d + n)))‖ = 0
  simp

/-- At level $n = 0$, whenever every orthogonal normal vector vanishes, no zero-section point
$[A, \vartheta, 0]$ is joined by a continuous path in $\mathrm{Th}(\gamma_{d, 0}^\perp)$ to
$\infty$. -/
theorem not_joined_thomZeroSectionPoint_basepoint_of_eq_zero {d : ℕ}
    {Θ : TangentialStructure.{u} d} (A : OrthonormalStiefel d 0) (ϑ : Θ.carrier)
    (hperp : ∀ p : OrthonormalNormalDisk d 0, p.vec = 0) :
    ¬ Joined (thomZeroSectionPoint A ϑ) (MadsenTillmannThomSpace d Θ 0).basepoint := by
  rintro ⟨γ⟩
  let f : C(unitInterval, ℝ) := (thomRadialNorm d Θ 0).comp γ.toContinuousMap
  have hval : ∀ t : unitInterval, f t = 0 ∨ f t = 1 := fun t ↦ by
    change thomRadialNorm d Θ 0 (γ t) = 0 ∨ thomRadialNorm d Θ 0 (γ t) = 1
    generalize γ t = q
    induction q using Quotient.inductionOn with
    | h o => cases o with
      | inl _ => exact Or.inr rfl
      | inr p => left; change ‖p.1.vec‖ = 0; simp [hperp p.1]
  have hf0 : f 0 = 0 := by
    change thomRadialNorm d Θ 0 (γ 0) = 0
    rw [γ.source]
    simp
  have hf1 : f 1 = 1 := by
    change thomRadialNorm d Θ 0 (γ 1) = 1
    rw [γ.target]
    simp
  obtain ⟨t, _, htU, htV⟩ := isPreconnected_univ (α := unitInterval)
    (f ⁻¹' Set.Iio (1 / 2)) (f ⁻¹' Set.Ioi (1 / 2))
    (isOpen_Iio.preimage f.continuous) (isOpen_Ioi.preimage f.continuous)
    (fun t _ ↦ (hval t).imp
      (fun h0 ↦ by change f t < 1 / 2; rw [h0]; norm_num)
      (fun h1 ↦ by change 1 / 2 < f t; rw [h1]; norm_num))
    ⟨0, trivial, by change f 0 < 1 / 2; rw [hf0]; norm_num⟩
    ⟨1, trivial, by change 1 / 2 < f 1; rw [hf1]; norm_num⟩
  have hlt1 : f t < 1 / 2 := htU
  have hlt2 : 1 / 2 < f t := htV
  linarith

/-- At $d = 1$ and $n = 0$, every normal vector in $\gamma_{1, 0}^\perp$ vanishes, so every
zero-section point lies in a path component distinct from $\infty$. -/
theorem not_joined_thomZeroSectionPoint_one_zero {Θ : TangentialStructure.{u} 1}
    (A : OrthonormalStiefel 1 0) (ϑ : Θ.carrier) :
    ¬ Joined (thomZeroSectionPoint A ϑ) (MadsenTillmannThomSpace 1 Θ 0).basepoint := by
  refine not_joined_thomZeroSectionPoint_basepoint_of_eq_zero A ϑ fun p ↦ ?_
  have hsq : p.frame.1 0 0 * p.frame.1 0 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.transpose_apply] using congr_fun (congr_fun p.frame.2 0) 0
  have hne : p.frame.1 0 0 ≠ 0 := fun hz ↦ by
    rw [hz, zero_mul] at hsq
    exact zero_ne_one hsq
  have hor : p.frame.1 0 0 * p.vec.ofLp 0 = 0 := by
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using congr_fun p.ortho 0
  ext i
  fin_cases i
  exact (mul_eq_zero.mp hor).resolve_left hne

private def suspNormalVec {m : ℕ} (t : unitInterval) (v : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 <|
    Fin.snoc (fun i : Fin m ↦ Real.sqrt (4 * (t : ℝ) * (1 - (t : ℝ))) * v i) (2 * (t : ℝ) - 1)

private lemma suspNormalVec_norm_sq {m : ℕ} (t : unitInterval) (v : EuclideanSpace ℝ (Fin m)) :
    ‖suspNormalVec t v‖ ^ 2 = 1 - 4 * (t : ℝ) * (1 - (t : ℝ)) * (1 - ‖v‖ ^ 2) := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have h4 : 0 ≤ 4 * (t : ℝ) * (1 - (t : ℝ)) := by nlinarith
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  simp only [suspNormalVec, WithLp.ofLp_toLp, Fin.snoc_castSucc, Fin.snoc_last, mul_pow,
    Real.sq_sqrt h4, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
  ring

private lemma suspNormalVec_norm_le_one {m : ℕ} (t : unitInterval)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ ≤ 1) : ‖suspNormalVec t v‖ ≤ 1 := by
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  have hsq : ‖suspNormalVec t v‖ ^ 2 ≤ 1 ^ 2 := by
    rw [suspNormalVec_norm_sq]
    nlinarith [mul_nonneg (by nlinarith : 0 ≤ 4 * (t : ℝ) * (1 - (t : ℝ)))
      (by nlinarith [norm_nonneg v] : 0 ≤ 1 - ‖v‖ ^ 2)]
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma suspNormalVec_norm_eq_one_zero {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖suspNormalVec 0 v‖ = 1 := by
  have hsq : ‖suspNormalVec 0 v‖ ^ 2 = 1 := by
    rw [suspNormalVec_norm_sq]
    simp
  nlinarith [norm_nonneg (suspNormalVec 0 v)]

private lemma suspNormalVec_norm_eq_one_one {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) :
    ‖suspNormalVec 1 v‖ = 1 := by
  have hsq : ‖suspNormalVec 1 v‖ ^ 2 = 1 := by
    rw [suspNormalVec_norm_sq]
    simp
  nlinarith [norm_nonneg (suspNormalVec 1 v)]

private lemma suspNormalVec_norm_eq_one_of_norm_eq_one {m : ℕ} (t : unitInterval)
    {v : EuclideanSpace ℝ (Fin m)} (hv : ‖v‖ = 1) : ‖suspNormalVec t v‖ = 1 := by
  have hsq : ‖suspNormalVec t v‖ ^ 2 = 1 := by
    rw [suspNormalVec_norm_sq, hv]
    ring
  nlinarith [norm_nonneg (suspNormalVec t v)]

private lemma suspNormalVec_ortho {d n : ℕ} (t : unitInterval) (p : OrthonormalNormalDisk d n) :
    p.frame.stabilize.1.transpose *ᵥ (suspNormalVec t p.vec).ofLp = 0 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  change ∑ i : Fin ((d + n) + 1),
      Fin.lastCases (0 : ℝ) (fun k : Fin (d + n) ↦ p.frame.1 k j) i *
        (suspNormalVec t p.vec).ofLp i = 0
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_last, zero_mul, add_zero, Fin.lastCases_castSucc, suspNormalVec,
    WithLp.ofLp_toLp, Fin.snoc_castSucc]
  have hortho := congr_fun p.ortho j
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply] at hortho
  calc ∑ k : Fin (d + n), p.frame.1 k j * (Real.sqrt (4 * (t : ℝ) * (1 - (t : ℝ))) * p.vec k)
      = Real.sqrt (4 * (t : ℝ) * (1 - (t : ℝ))) * ∑ k : Fin (d + n), p.frame.1 k j * p.vec k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = Real.sqrt (4 * (t : ℝ) * (1 - (t : ℝ))) * 0 := congrArg _ hortho
    _ = 0 := mul_zero _

private lemma continuous_suspNormalVec (m : ℕ) :
    Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin m) ↦ suspNormalVec q.1 q.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (m + 1) ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  refine Fin.lastCases ?_ (fun k ↦ ?_) i
  · simp only [Fin.snoc_last]; fun_prop
  · simp only [Fin.snoc_castSucc]
    have h1 : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin m) ↦
        Real.sqrt (4 * (q.1 : ℝ) * (1 - (q.1 : ℝ)))) := by fun_prop
    have h2 : Continuous (fun q : unitInterval × EuclideanSpace ℝ (Fin m) ↦ q.2 k) :=
      (continuous_apply k).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin m ↦ ℝ)).comp continuous_snd)
    exact h1.mul h2

/-- Adjoint bonding morphism $\mathrm{Th}(\gamma_{d, n}^\perp) \to
\Omega \mathrm{Th}(\gamma_{d, n+1}^\perp)$ of the Madsen–Tillmann spectrum. -/
def madsenTillmannAdjointBond (d : ℕ) (Θ : TangentialStructure.{u} d) (n : ℕ) :
    MadsenTillmannThomSpace d Θ n ⟶
      PaperLib.BasedTopologicalSpace.loopFunctor.obj (MadsenTillmannThomSpace d Θ (n + 1)) :=
  let Y := MadsenTillmannThomSpace d Θ (n + 1)
  let diskLift : (OrthonormalNormalDisk d n × Θ.carrier) × unitInterval →
      OrthonormalNormalDisk d (n + 1) × Θ.carrier := fun q ↦
    (⟨q.1.1.frame.stabilize, suspNormalVec q.2 q.1.1.vec,
        suspNormalVec_ortho q.2 q.1.1, suspNormalVec_norm_le_one q.2 q.1.1.norm_le_one⟩, q.1.2)
  have hDiskLift : Continuous diskLift := by
    refine (continuous_induced_rng.mpr ?_).prodMk (continuous_snd.comp continuous_fst)
    have hf : Continuous (fun q : (OrthonormalNormalDisk d n × Θ.carrier) × unitInterval ↦
        q.1.1.frame.stabilize) :=
      (OrthonormalStiefel.continuous_stabilize d n).comp
        ((OrthonormalNormalDisk.continuous_frame d n).comp (continuous_fst.comp continuous_fst))
    have hv : Continuous (fun q : (OrthonormalNormalDisk d n × Θ.carrier) × unitInterval ↦
        suspNormalVec q.2 q.1.1.vec) :=
      (continuous_suspNormalVec (d + n)).comp (continuous_snd.prodMk
        ((OrthonormalNormalDisk.continuous_vec d n).comp (continuous_fst.comp continuous_fst)))
    exact hf.prodMk hv
  let diskUncurry : C((OrthonormalNormalDisk d n × Θ.carrier) × unitInterval, Y.carrier) :=
    ⟨fun q ↦ Quotient.mk (madsenTillmannThomSetoid d Θ (n + 1)) (.inr (diskLift q)),
      continuous_quotient_mk'.comp (continuous_inr.comp hDiskLift)⟩
  let sumToLoop : PUnit.{1} ⊕ (OrthonormalNormalDisk d n × Θ.carrier) →
      (PaperLib.BasedTopologicalSpace.loopFunctor.obj Y).carrier :=
    Sum.elim (fun _ ↦ Path.refl Y.basepoint) fun p ↦
      { toContinuousMap := diskUncurry.curry p
        source' := Quotient.sound <| Or.inl ⟨suspNormalVec_norm_eq_one_zero p.1.vec, trivial⟩
        target' := Quotient.sound <| Or.inl ⟨suspNormalVec_norm_eq_one_one p.1.vec, trivial⟩ }
  have hContSum : Continuous sumToLoop :=
    continuous_sum_dom.mpr
      ⟨continuous_const, continuous_induced_rng.mpr diskUncurry.curry.continuous⟩
  { toContinuousMap :=
      { toFun := Quotient.lift sumToLoop (by
          rintro x y (⟨hx, hy⟩ | ⟨g, rfl⟩)
          · have hbd : ∀ z, IsThomBoundary d Θ n z → sumToLoop z = Path.refl Y.basepoint := by
              rintro (_ | p) hz
              · rfl
              · exact Path.ext <| funext fun t ↦ Quotient.sound <| Or.inl
                  ⟨suspNormalVec_norm_eq_one_of_norm_eq_one t hz, trivial⟩
            exact (hbd x hx).trans (hbd y hy).symm
          · cases y with
            | inl _ => rfl
            | inr p =>
              exact Path.ext <| funext fun t ↦ Quotient.sound <| Or.inr ⟨g,
                congrArg Sum.inr <| Prod.ext
                  (OrthonormalNormalDisk.toProd_injective <|
                    Prod.ext (OrthonormalStiefel.stabilize_smul g p.1.frame) rfl) rfl⟩)
        continuous_toFun := continuous_quot_lift _ hContSum }
    map_basepoint := rfl }

/-- Covariant levelwise pointed morphism $\mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta_1)) \to
\mathrm{Th}(\gamma_{d, n}^\perp \to B_n(\Theta_2))$ induced by a tangential morphism. -/
def madsenTillmannMapLevel {d : ℕ} {Θ₁ Θ₂ : TangentialStructure.{u} d} {n : ℕ}
    (φ : TangentialStructureHom Θ₁ Θ₂) :
    MadsenTillmannThomSpace d Θ₁ n ⟶ MadsenTillmannThomSpace d Θ₂ n where
  toContinuousMap :=
    { toFun := Quotient.lift
        (Sum.elim (fun _ ↦ (MadsenTillmannThomSpace d Θ₂ n).basepoint) fun p ↦
          Quotient.mk (madsenTillmannThomSetoid d Θ₂ n) (.inr (p.1, φ p.2)))
        (by
          rintro x y (⟨hx, hy⟩ | ⟨g, rfl⟩)
          · have hbd : ∀ z, IsThomBoundary d Θ₁ n z →
                Sum.elim (fun _ ↦ (MadsenTillmannThomSpace d Θ₂ n).basepoint)
                  (fun p ↦ Quotient.mk (madsenTillmannThomSetoid d Θ₂ n) (.inr (p.1, φ p.2))) z =
                (MadsenTillmannThomSpace d Θ₂ n).basepoint := by
              rintro (_ | p) hz
              · rfl
              · exact Quotient.sound <| Or.inl ⟨hz, trivial⟩
            exact (hbd x hx).trans (hbd y hy).symm
          · cases y with
            | inl _ => rfl
            | inr p =>
              exact Quotient.sound <| Or.inr
                ⟨g, congrArg Sum.inr <| Prod.ext rfl (φ.map_smul g p.2)⟩)
      continuous_toFun := continuous_quot_lift _ <| continuous_sum_dom.mpr
        ⟨continuous_const, continuous_quotient_mk'.comp <|
          continuous_inr.comp (continuous_id.prodMap φ.toContinuousMap.continuous)⟩ }
  map_basepoint := rfl

private lemma basedHom_ext {X Y : TauCeti.BasedTopologicalSpace.{u}} {f g : X ⟶ Y}
    (h : ∀ x, f.toContinuousMap x = g.toContinuousMap x) : f = g := by
  cases f; cases g; congr 1; exact ContinuousMap.ext h

/-- Universe-polymorphic one-point based topological space. -/
def pointedSingletonSpace : TauCeti.BasedTopologicalSpace.{u} where
  carrier := PUnit.{u + 1}
  basepoint := PUnit.unit

/-- Unshifted Madsen–Tillmann sequential spectrum $(\mathrm{Th}(\gamma_{d, n}^\perp))_{n \ge 0}$.
-/
def baseMadsenTillmannSpectrum (d : ℕ) (Θ : TangentialStructure.{u} d) :
    PaperLib.TopSequentialSpectrum.{u} where
  level n := MadsenTillmannThomSpace d Θ n
  adjointStructureMap n := madsenTillmannAdjointBond d Θ n

private lemma madsenTillmannAdjointBond_naturality {d : ℕ} {Θ₁ Θ₂ : TangentialStructure.{u} d}
    (φ : TangentialStructureHom Θ₁ Θ₂) (n : ℕ) :
    madsenTillmannAdjointBond d Θ₁ n ≫
        PaperLib.BasedTopologicalSpace.loopFunctor.map (madsenTillmannMapLevel φ) =
      madsenTillmannMapLevel φ ≫ madsenTillmannAdjointBond d Θ₂ n := by
  refine basedHom_ext fun x ↦ Quotient.inductionOn x fun o ↦ ?_
  rw [TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
    TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
    TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
    TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp]
  refine Path.ext <| funext fun t ↦ ?_
  refine (TauCeti.BasedTopologicalSpace.Hom.loopSpace_apply' (madsenTillmannMapLevel φ)
    ((madsenTillmannAdjointBond d Θ₁ n).toContinuousMap _) t).trans ?_
  cases o <;> rfl

private def baseMadsenTillmannMap {d : ℕ} {Θ₁ Θ₂ : TangentialStructure.{u} d}
    (φ : TangentialStructureHom Θ₁ Θ₂) :
    baseMadsenTillmannSpectrum d Θ₁ ⟶ baseMadsenTillmannSpectrum d Θ₂ where
  app _ := madsenTillmannMapLevel φ
  comm n := madsenTillmannAdjointBond_naturality φ n

/-- Prepends $m$ trivial singleton spectrum levels to shift a `TopSequentialSpectrum` upward. -/
@[expose] def prependPointLevels :
    ℕ → PaperLib.TopSequentialSpectrum.{u} → PaperLib.TopSequentialSpectrum.{u}
  | 0, E => E
  | m + 1, E =>
    { level
        | 0 => pointedSingletonSpace.{u}
        | k + 1 => (prependPointLevels m E).level k
      adjointStructureMap
        | 0 => { toContinuousMap := ContinuousMap.const _ (Path.refl _), map_basepoint := rfl }
        | k + 1 => (prependPointLevels m E).adjointStructureMap k }

private def prependPointLevelsMap : ∀ (m : ℕ) {E₁ E₂ : PaperLib.TopSequentialSpectrum.{u}},
    (E₁ ⟶ E₂) → (prependPointLevels m E₁ ⟶ prependPointLevels m E₂)
  | 0, _, _, f => f
  | m + 1, _, _, f =>
    { app
        | 0 => 𝟙 pointedSingletonSpace.{u}
        | k + 1 => (prependPointLevelsMap m f).app k
      comm
        | 0 => basedHom_ext fun _ ↦ by
            rw [TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
              TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
              TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
              TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp,
              TauCeti.BasedTopologicalSpace.id_eq_hom_id,
              TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_id]
            exact Path.ext <| funext fun t ↦
              (TauCeti.BasedTopologicalSpace.Hom.loopSpace_apply'
                ((prependPointLevelsMap m f).app 0) _ t).trans
                (((prependPointLevelsMap m f).app 0).map_basepoint)
        | k + 1 => (prependPointLevelsMap m f).comm k }

private lemma prependPointLevelsMap_id (m : ℕ) (E : PaperLib.TopSequentialSpectrum.{u}) (n : ℕ) :
    (prependPointLevelsMap m (𝟙 E)).app n = 𝟙 ((prependPointLevels m E).level n) := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => cases n with | zero => rfl | succ k => exact ih k

private lemma prependPointLevelsMap_comp (m : ℕ) {E₁ E₂ E₃ : PaperLib.TopSequentialSpectrum.{u}}
    (f : E₁ ⟶ E₂) (g : E₂ ⟶ E₃) (n : ℕ) :
    (prependPointLevelsMap m (f ≫ g)).app n =
      (prependPointLevelsMap m f).app n ≫ (prependPointLevelsMap m g).app n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih => cases n with | zero => exact (Category.id_comp _).symm | succ k => exact ih k

/-- Shifted Madsen–Tillmann sequential spectrum $\Sigma \mathrm{MT}\theta$ in
`PaperLib.TopSequentialSpectrum.{u}`, indexed so that $\Omega^\infty(\Sigma \mathrm{MT}\theta) =
\Omega^{\infty - 1} \mathrm{MT}\theta$. -/
def shiftedMadsenTillmannSpectrum (d : ℕ) (Θ : TangentialStructure.{u} d) :
    PaperLib.TopSequentialSpectrum.{u} :=
  match d with
  | 0 => PaperLib.TopSequentialSpectrum.shiftOneFunctor.obj (baseMadsenTillmannSpectrum 0 Θ)
  | m + 1 => prependPointLevels m (baseMadsenTillmannSpectrum (m + 1) Θ)

/-- Morphism of shifted Madsen–Tillmann sequential spectra induced by `TangentialStructureHom`. -/
def shiftedMadsenTillmannMap {d : ℕ} {Θ₁ Θ₂ : TangentialStructure.{u} d}
    (φ : TangentialStructureHom Θ₁ Θ₂) :
    shiftedMadsenTillmannSpectrum d Θ₁ ⟶ shiftedMadsenTillmannSpectrum d Θ₂ :=
  match d, Θ₁, Θ₂, φ with
  | 0, _, _, φ => PaperLib.TopSequentialSpectrum.shiftOneFunctor.map (baseMadsenTillmannMap φ)
  | m + 1, _, _, φ => prependPointLevelsMap m (baseMadsenTillmannMap φ)

/-- Levelwise identity law for `shiftedMadsenTillmannMap` on `TangentialStructureHom.id`. -/
theorem shiftedMadsenTillmannMap_id {d : ℕ} (Θ : TangentialStructure.{u} d) (n : ℕ) :
    (shiftedMadsenTillmannMap (TangentialStructureHom.id Θ)).app n =
      𝟙 ((shiftedMadsenTillmannSpectrum d Θ).level n) := by
  have hbase : baseMadsenTillmannMap (TangentialStructureHom.id Θ) =
      𝟙 (baseMadsenTillmannSpectrum d Θ) := by
    ext k : 2
    refine basedHom_ext fun x ↦ Quotient.inductionOn x fun o ↦ ?_
    rw [PaperLib.TopSequentialSpectrum.id_app, TauCeti.BasedTopologicalSpace.id_eq_hom_id,
      TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_id]
    cases o <;> rfl
  cases d with
  | zero =>
    dsimp [shiftedMadsenTillmannMap, shiftedMadsenTillmannSpectrum]
    rw [hbase]
    rfl
  | succ m =>
    dsimp [shiftedMadsenTillmannMap, shiftedMadsenTillmannSpectrum]
    rw [hbase]
    exact prependPointLevelsMap_id m _ n

/-- Levelwise composition law for `shiftedMadsenTillmannMap` under `TangentialStructureHom.comp`.
-/
theorem shiftedMadsenTillmannMap_comp {d : ℕ} {Θ₁ Θ₂ Θ₃ : TangentialStructure.{u} d}
    (ψ : TangentialStructureHom Θ₂ Θ₃) (φ : TangentialStructureHom Θ₁ Θ₂) (n : ℕ) :
    (shiftedMadsenTillmannMap (ψ.comp φ)).app n =
      (shiftedMadsenTillmannMap φ).app n ≫ (shiftedMadsenTillmannMap ψ).app n := by
  have hbase : baseMadsenTillmannMap (ψ.comp φ) =
      baseMadsenTillmannMap φ ≫ baseMadsenTillmannMap ψ := by
    ext k : 2
    refine basedHom_ext fun x ↦ Quotient.inductionOn x fun o ↦ ?_
    rw [PaperLib.TopSequentialSpectrum.comp_app, TauCeti.BasedTopologicalSpace.comp_eq_hom_comp,
      TauCeti.BasedTopologicalSpace.Hom.toContinuousMap_comp]
    cases o <;> rfl
  cases d with
  | zero =>
    dsimp [shiftedMadsenTillmannMap, shiftedMadsenTillmannSpectrum]
    rw [hbase]
    rfl
  | succ m =>
    dsimp [shiftedMadsenTillmannMap, shiftedMadsenTillmannSpectrum]
    rw [hbase]
    exact prependPointLevelsMap_comp m _ _ n

end PaperLib.AlgebraicTopology.ClassifyingSpace
