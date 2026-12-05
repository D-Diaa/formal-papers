module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Analysis.Quaternion

import Mathlib.Analysis.Complex.Circle

/-!
# Odd Real Projective Spaces and Quaternionic-Involutive Complex Projective Spaces

This module develops complex-pair quaternion identifications, the quadratic quaternionic Hopf map
$\eta_{\mathbb{H}}(a) = a \mathbf{i} \bar{a}$ on $\mathbb{H}$, complex unit spheres
$S(\mathbb{C}^m)$ and odd real projective spaces $\mathbb{RP}^{2m-1}$ (`RealProjectiveOdd`) with
their complex-structure involution, and quaternionic unit spheres $S(\mathbb{H}^k)$ and complex
projective spaces $\mathbb{CP}^{2k-1}$ (`ComplexProjectiveQuat`) realized as right-$U(1)$ quotients
with their quaternionic right-$\mathbf{j}$ involution. We prove compact Hausdorff topologies on
all spheres and projective quotients and establish jointly continuous, free, fixed-point-free
actions of `Multiplicative (ZMod 2)`.

## Main declarations

- `quatI`, `quatJ`, `complexPairToQuat`, `quatHopf`: imaginary quaternion units $\mathbf{i}$ and
  $\mathbf{j}$, the $\mathbb{R}$-linear isometric identification
  $\psi : \mathbb{C} \times \mathbb{C} \to \mathbb{H}$ intertwining complex multiplication by $i$
  with right multiplication by $\mathbf{j}$, and the pure-imaginary quadratic Hopf map
  $a \mapsto a \mathbf{i} \bar{a}$.
- `ComplexUnitSphere`, `complexAntipodalSetoid`, `RealProjectiveOdd`: unit spheres
  $S(\mathbb{C}^m)$, antipodal quotient $\mathbb{RP}^{2m-1}$ with compact Hausdorff topology,
  `RealProjectiveOdd.involution`, and free `Multiplicative (ZMod 2)` action
  (`RealProjectiveOdd.isFreeAction_zmod2`, `RealProjectiveOdd.isFixedPointFreeAction_zmod2`).
- `QuatUnitSphere`, `quatU1Setoid`, `ComplexProjectiveQuat`: quaternionic unit spheres
  $S(\mathbb{H}^k)$, right-$U(1)$ quotient $\mathbb{CP}^{2k-1}$ with compact Hausdorff topology,
  `ComplexProjectiveQuat.involution`, and free `Multiplicative (ZMod 2)` action
  (`ComplexProjectiveQuat.isFreeAction_zmod2`,
  `ComplexProjectiveQuat.isFixedPointFreeAction_zmod2`).
-/

@[expose] public section

open scoped Quaternion

private lemma t2Space_quotient_of_isOpenQuotientMap_of_isClosed_rel {X : Type*}
    [TopologicalSpace X] (s : Setoid X) (hopen : IsOpenQuotientMap (Quotient.mk s))
    (hclosed : IsClosed { p : X × X | s.r p.1 p.2 }) :
    T2Space (Quotient s) := by
  rw [t2_iff_isClosed_diagonal]
  have hprod : IsOpenQuotientMap (Prod.map (Quotient.mk s) (Quotient.mk s)) :=
    hopen.prodMap hopen
  rw [← hprod.isQuotientMap.isClosed_preimage]
  convert hclosed using 1
  ext ⟨x, y⟩
  simp [Set.mem_diagonal_iff, Quotient.eq]

private lemma continuousSMul_of_discrete_left (G X : Type*) [TopologicalSpace G]
    [DiscreteTopology G] [TopologicalSpace X] [SMul G X] [ContinuousConstSMul G X] :
    ContinuousSMul G X :=
  ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩

private lemma coeComplex_mul_star_eq_one {u : ℂ} (hu : Complex.normSq u = 1) :
    (u : ℍ) * ((star u : ℂ) : ℍ) = 1 := by
  rw [← Quaternion.coeComplex_mul]
  have hmul : u * star u = 1 :=
    Complex.ext (by simpa [Complex.mul_re, Complex.normSq_apply] using hu)
      (by simp [Complex.mul_im]; ring)
  rw [hmul, Quaternion.coeComplex_one]

private def mkCircleOfNormSq {u : ℂ} (hu : Complex.normSq u = 1) : Circle :=
  ⟨u, mem_sphere_zero_iff_norm.mpr (by
    have hsq : ‖u‖ ^ 2 = 1 := by rwa [← Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg u])⟩

private lemma compactSpace_of_sum_norm_sq_eq_one {E : Type*} [SeminormedAddCommGroup E]
    [ProperSpace E] {n : ℕ} {φ : E → ℝ} (hφ_cont : Continuous φ)
    (hφ_eq : ∀ x : E, φ x = ‖x‖ ^ 2) :
    CompactSpace { v : Fin n → E // ∑ i : Fin n, φ (v i) = 1 } := by
  change CompactSpace { v : Fin n → E | ∑ i : Fin n, φ (v i) = 1 }
  rw [← isCompact_iff_compactSpace]
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_eq (continuous_finsetSum _ fun i _ ↦ hφ_cont.comp (continuous_apply i))
      continuous_const)
    ((Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun v hv ↦ ?_⟩)
  rw [Metric.mem_closedBall, dist_pi_le_iff zero_le_one]
  intro i
  rw [Pi.zero_apply, dist_zero_right, ← sq_le_one_iff₀ (norm_nonneg _), ← hφ_eq]
  exact (Finset.single_le_sum (fun j _ ↦ hφ_eq (v j) ▸ sq_nonneg _) (Finset.mem_univ i)).trans_eq hv

private lemma mulAction_zmod2_of_involution {X : Type*} {τ : X → X} (hτ : ∀ x, τ (τ x) = x) :
    let _ : SMul (Multiplicative (ZMod 2)) X := ⟨fun g x ↦ if g = 1 then x else τ x⟩
    ∀ (g₁ g₂ : Multiplicative (ZMod 2)) (x : X), (g₁ * g₂) • x = g₁ • (g₂ • x) := by
  intro _ g₁ g₂ x
  have hgen : ∀ y : X, Multiplicative.ofAdd (1 : ZMod 2) • y = τ y := fun y ↦
    ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h)
  rcases eq_or_ne g₁ 1 with rfl | hg₁ <;> rcases eq_or_ne g₂ 1 with rfl | hg₂
  · rfl
  · rw [one_mul]; rfl
  · rw [mul_one]; rfl
  · rw [eq_ofAdd_one_of_ne_one hg₁, eq_ofAdd_one_of_ne_one hg₂]
    have hmul : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
      decide
    rw [hmul, hgen, hgen, hτ]; rfl

/-! ### Quaternion units, complex-pair identification, and quadratic Hopf map -/

section QuaternionAlgebraicHopf

/-- The first imaginary quaternion unit $\mathbf{i} = \langle 0, 1, 0, 0 \rangle \in \mathbb{H}$. -/
def quatI : ℍ := ⟨0, 1, 0, 0⟩

theorem quatI_def : quatI = (⟨0, 1, 0, 0⟩ : ℍ) := rfl

@[simp, grind =] theorem quatI_re : quatI.re = 0 := rfl

@[simp, grind =] theorem quatI_imI : quatI.imI = 1 := rfl

@[simp, grind =] theorem quatI_imJ : quatI.imJ = 0 := rfl

@[simp, grind =] theorem quatI_imK : quatI.imK = 0 := rfl

/-- Squaring `quatI` in $\mathbb{H}$ gives $-1$. -/
@[simp, grind =] theorem quatI_mul_quatI : quatI * quatI = -1 := by ext <;> simp

/-- The reduced squared norm of `quatI` is $1$. -/
@[simp, grind =]
theorem normSq_quatI : Quaternion.normSq quatI = 1 := by simp [Quaternion.normSq_def']

/-- Conjugating `quatI` negates it. -/
@[simp, grind =] theorem star_quatI : star quatI = -quatI := by ext <;> simp

/-- The second imaginary quaternion unit $\mathbf{j} = \langle 0, 0, 1, 0 \rangle \in \mathbb{H}$.
-/
def quatJ : ℍ := ⟨0, 0, 1, 0⟩

theorem quatJ_def : quatJ = (⟨0, 0, 1, 0⟩ : ℍ) := rfl

@[simp, grind =] theorem quatJ_re : quatJ.re = 0 := rfl

@[simp, grind =] theorem quatJ_imI : quatJ.imI = 0 := rfl

@[simp, grind =] theorem quatJ_imJ : quatJ.imJ = 1 := rfl

@[simp, grind =] theorem quatJ_imK : quatJ.imK = 0 := rfl

/-- Squaring `quatJ` in $\mathbb{H}$ gives $-1$. -/
@[simp, grind =] theorem quatJ_mul_quatJ : quatJ * quatJ = -1 := by ext <;> simp

/-- The reduced squared norm of `quatJ` is $1$. -/
@[simp, grind =]
theorem normSq_quatJ : Quaternion.normSq quatJ = 1 := by simp [Quaternion.normSq_def']

/-- Conjugating `quatJ` negates it. -/
@[simp, grind =] theorem star_quatJ : star quatJ = -quatJ := by ext <;> simp

/-- Moving `quatJ` past an embedded complex scalar conjugates the complex scalar:
$\iota_{\mathbb{C}}(u)\mathbf{j} = \mathbf{j}\iota_{\mathbb{C}}(\bar{u})$. -/
theorem coeComplex_mul_quatJ (u : ℂ) : (u : ℍ) * quatJ = quatJ * ((star u : ℂ) : ℍ) := by
  ext <;> simp

/-- Embedded complex scalars in $\mathbb{R} \oplus \mathbb{R}\mathbf{i} \subseteq \mathbb{H}$
commute with `quatI`. -/
theorem coeComplex_comm_quatI (u : ℂ) : (u : ℍ) * quatI = quatI * (u : ℍ) := by ext <;> simp

/-- Coordinate identification $\psi(w_1, w_2) = \mathrm{Re}\,w_1 + (\mathrm{Re}\,w_2)\mathbf{i} +
(\mathrm{Im}\,w_1)\mathbf{j} + (\mathrm{Im}\,w_2)\mathbf{k} \in \mathbb{H}$ of a pair of complex
numbers with a quaternion. -/
def complexPairToQuat (w₁ w₂ : ℂ) : ℍ := ⟨w₁.re, w₂.re, w₁.im, w₂.im⟩

theorem complexPairToQuat_def (w₁ w₂ : ℂ) :
    complexPairToQuat w₁ w₂ = ⟨w₁.re, w₂.re, w₁.im, w₂.im⟩ := rfl

@[simp, grind =] theorem complexPairToQuat_re (w₁ w₂ :
    ℂ) : (complexPairToQuat w₁ w₂).re = w₁.re := rfl

@[simp, grind =] theorem complexPairToQuat_imI (w₁ w₂ :
    ℂ) : (complexPairToQuat w₁ w₂).imI = w₂.re := rfl

@[simp, grind =] theorem complexPairToQuat_imJ (w₁ w₂ :
    ℂ) : (complexPairToQuat w₁ w₂).imJ = w₁.im := rfl

@[simp, grind =] theorem complexPairToQuat_imK (w₁ w₂ :
    ℂ) : (complexPairToQuat w₁ w₂).imK = w₂.im := rfl

/-- Continuity of `complexPairToQuat` composed with two continuous complex-valued maps. -/
theorem continuous_complexPairToQuat {X : Type*} [TopologicalSpace X] {f g : X → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ complexPairToQuat (f x) (g x)) := by
  have htuple : Continuous (fun x ↦
      Quaternion.linearIsometryEquivTuple (complexPairToQuat (f x) (g x))) := by
    rw [← (EuclideanSpace.equiv (Fin 4) ℝ).comp_continuous_iff, continuous_pi_iff]
    intro c
    fin_cases c
    · exact Complex.continuous_re.comp hf
    · exact Complex.continuous_re.comp hg
    · exact Complex.continuous_im.comp hf
    · exact Complex.continuous_im.comp hg
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp htuple

/-- `complexPairToQuat` preserves reduced squared norms:
$N(\psi(w_1, w_2)) = |w_1|^2 + |w_2|^2$. -/
@[simp, grind =] theorem normSq_complexPairToQuat (w₁ w₂ : ℂ) :
    Quaternion.normSq (complexPairToQuat w₁ w₂) = Complex.normSq w₁ + Complex.normSq w₂ := by
  simp only [Quaternion.normSq_def', Complex.normSq_apply, complexPairToQuat_re,
    complexPairToQuat_imI, complexPairToQuat_imJ, complexPairToQuat_imK]
  ring

/-- `complexPairToQuat` commutes with simultaneous negation. -/
@[simp, grind =] theorem complexPairToQuat_neg (w₁ w₂ : ℂ) :
    complexPairToQuat (-w₁) (-w₂) = -complexPairToQuat w₁ w₂ := by ext <;> simp

/-- Right multiplication of `complexPairToQuat w₁ w₂` by `quatJ` corresponds to left multiplication
of both complex arguments by `Complex.I`. -/
@[simp, grind =] theorem complexPairToQuat_mul_quatJ (w₁ w₂ : ℂ) :
    complexPairToQuat w₁ w₂ * quatJ = complexPairToQuat (Complex.I * w₁) (Complex.I * w₂) := by
  ext <;> simp

/-- The pure-imaginary quadratic quaternionic Hopf map
$\eta_{\mathbb{H}}(a) := a \mathbf{i} \bar{a} \in \mathbb{H}$. -/
def quatHopf (a : ℍ) : ℍ := a * ⟨0, 1, 0, 0⟩ * star a

theorem quatHopf_def (a : ℍ) : quatHopf a = a * ⟨0, 1, 0, 0⟩ * star a := rfl

/-- Continuity of `quatHopf : ℍ → ℍ`. -/
theorem continuous_quatHopf : Continuous quatHopf := by
  have hstar : Continuous (star : ℍ → ℍ) := by
    have hsub : (star : ℍ → ℍ) = fun a ↦ ((2 * a.re : ℝ) : ℍ) - a := by
      ext a <;> simp
      ring
    rw [hsub]
    exact (Quaternion.continuous_coe.comp
      (continuous_const.mul Quaternion.continuous_re)).sub continuous_id
  exact (continuous_id.mul continuous_const).mul hstar

/-- Conjugating `quatHopf a` negates it: $\overline{a \mathbf{i} \bar{a}} = -a \mathbf{i} \bar{a}$.
-/
@[simp, grind =] theorem star_quatHopf (a : ℍ) : star (quatHopf a) = -quatHopf a := by
  rw [quatHopf_def, ← quatI_def, star_mul, star_mul, star_star, star_quatI, ← mul_assoc, mul_neg,
    neg_mul]

/-- The real component of `quatHopf a` vanishes identically (`quatHopf a` is pure imaginary). -/
@[simp, grind =] theorem re_quatHopf (a : ℍ) : (quatHopf a).re = 0 := by
  have h := congrArg (fun q : ℍ ↦ q.re) (star_quatHopf a)
  simp only [QuaternionAlgebra.re_star, zero_mul, add_zero, Quaternion.re_neg] at h
  linarith

/-- The sum of squares of the three imaginary components of `quatHopf a` equals
`(Quaternion.normSq a) ^ 2`. -/
theorem sum_sq_im_quatHopf (a : ℍ) :
    (quatHopf a).imI ^ 2 + (quatHopf a).imJ ^ 2 + (quatHopf a).imK ^ 2 =
      (Quaternion.normSq a) ^ 2 := by
  have hnorm : Quaternion.normSq (quatHopf a) = (Quaternion.normSq a) ^ 2 := by
    rw [quatHopf_def, ← quatI_def, map_mul, map_mul, normSq_quatI, Quaternion.normSq_star, mul_one,
      sq]
  rw [Quaternion.normSq_def', re_quatHopf] at hnorm
  linarith

/-- Right multiplication of $a \in \mathbb{H}$ by any unit complex number $u \in U(1)$ leaves
`quatHopf` invariant. -/
theorem quatHopf_mul_coeComplex (a : ℍ) {u : ℂ} (hu : Complex.normSq u = 1) :
    quatHopf (a * (u : ℍ)) = quatHopf a := by
  have hstar_coe : star (u : ℍ) = ((star u : ℂ) : ℍ) := by ext <;> simp
  have hu_mul : (u : ℍ) * star (u : ℍ) = 1 := hstar_coe ▸ coeComplex_mul_star_eq_one hu
  calc
    quatHopf (a * (u : ℍ)) = a * ((u : ℍ) * quatI) * (star (u : ℍ) * star a) := by
      simp only [quatHopf_def, ← quatI_def, star_mul, mul_assoc]
    _ = a * quatI * ((u : ℍ) * star (u : ℍ)) * star a := by
      rw [coeComplex_comm_quatI]
      simp only [mul_assoc]
    _ = quatHopf a := by
      rw [hu_mul, mul_one, quatHopf_def, quatI_def]

/-- Right multiplication by `quatJ` negates `quatHopf`:
$\eta_{\mathbb{H}}(a \mathbf{j}) = -\eta_{\mathbb{H}}(a)$. -/
@[simp, grind =] theorem quatHopf_mul_quatJ (a : ℍ) : quatHopf (a * quatJ) = -quatHopf a := by
  have hji : quatJ * quatI * star quatJ = -quatI := by ext <;> simp
  calc
    quatHopf (a * quatJ) = a * (quatJ * quatI * star quatJ) * star a := by
      simp only [quatHopf_def, ← quatI_def, star_mul, mul_assoc]
    _ = -quatHopf a := by
      rw [hji, mul_neg, neg_mul, quatHopf_def, quatI_def]

/-- `quatHopf` is even under negation: $\eta_{\mathbb{H}}(-a) = \eta_{\mathbb{H}}(a)$. -/
@[simp, grind =] theorem quatHopf_neg (a : ℍ) : quatHopf (-a) = quatHopf a := by simp [quatHopf_def]

end QuaternionAlgebraicHopf

/-! ### Complex unit spheres $S(\mathbb{C}^m)$ and odd real projective spaces $\mathbb{RP}^{2m-1}$
-/

/-- The unit sphere $S(\mathbb{C}^m) = \{z \in \mathbb{C}^m \mid \sum_j |z_j|^2 = 1\}$ in
$\mathbb{C}^m$. -/
def ComplexUnitSphere (m : ℕ) : Type :=
  { z : Fin m → ℂ // ∑ j : Fin m, Complex.normSq (z j) = 1 }

namespace ComplexUnitSphere

/-- Subspace topology on `ComplexUnitSphere m`. -/
instance instTopologicalSpace (m : ℕ) : TopologicalSpace (ComplexUnitSphere m) :=
  inferInstanceAs (TopologicalSpace { z : Fin m → ℂ // ∑ j : Fin m, Complex.normSq (z j) = 1 })

/-- Hausdorff separation on `ComplexUnitSphere m`. -/
instance instT2Space (m : ℕ) : T2Space (ComplexUnitSphere m) :=
  inferInstanceAs (T2Space { z : Fin m → ℂ // ∑ j : Fin m, Complex.normSq (z j) = 1 })

/-- `ComplexUnitSphere m` is compact, being closed and bounded in `Fin m → ℂ`. -/
instance instCompactSpace (m : ℕ) : CompactSpace (ComplexUnitSphere m) := by
  exact compactSpace_of_sum_norm_sq_eq_one Complex.continuous_normSq Complex.normSq_eq_norm_sq

/-- Pointwise coordinate extensionality on `ComplexUnitSphere m`. -/
@[ext] theorem ext {m : ℕ} {z w : ComplexUnitSphere m} (h : ∀ j : Fin m, z.1 j = w.1 j) : z = w :=
  Subtype.ext (funext h)

/-- The squared moduli of coordinates of $z \in S(\mathbb{C}^m)$ sum to $1$. -/
@[simp] theorem sum_normSq {m : ℕ} (z : ComplexUnitSphere m) :
    ∑ j : Fin m, Complex.normSq (z.1 j) = 1 := z.2

/-- Continuity of the ambient inclusion `ComplexUnitSphere m → (Fin m → ℂ)`. -/
theorem continuous_val {m : ℕ} : Continuous (Subtype.val : ComplexUnitSphere m → Fin m → ℂ) :=
  continuous_subtype_val

/-- Continuity of the $j$-th coordinate evaluation on `ComplexUnitSphere m`. -/
theorem continuous_apply {m : ℕ} (j : Fin m) : Continuous (fun z : ComplexUnitSphere m ↦ z.1 j) :=
  (_root_.continuous_apply j).comp continuous_subtype_val

/-- Every point on `ComplexUnitSphere m` has at least one nonzero coordinate. -/
theorem exists_ne_zero {m : ℕ} (z : ComplexUnitSphere m) : ∃ j : Fin m, z.1 j ≠ 0 := by
  by_contra! hall
  have hsum := z.sum_normSq
  simp [hall] at hsum

/-- `ComplexUnitSphere 0` is empty. -/
instance instIsEmptyZero : IsEmpty (ComplexUnitSphere 0) :=
  ⟨fun z ↦ by simpa using z.sum_normSq⟩

/-- Standard first basis vector $e_0 = (1, 0, \dots, 0) \in S(\mathbb{C}^{m+1})$. -/
noncomputable def basisZero (m : ℕ) : ComplexUnitSphere (m + 1) :=
  ⟨Pi.single (0 : Fin (m + 1)) (1 : ℂ), by simp [Pi.single_apply]⟩

theorem basisZero_def (m : ℕ) : (basisZero m).1 = Pi.single (0 : Fin (m + 1)) (1 : ℂ) := rfl

@[simp, grind =] theorem basisZero_apply_zero (m : ℕ) : (basisZero m).1 0 = 1 := by simp [basisZero]

/-- `ComplexUnitSphere (m + 1)` is nonempty. -/
instance instNonemptySucc (m : ℕ) : Nonempty (ComplexUnitSphere (m + 1)) := ⟨basisZero m⟩

/-- Antipodal negation on `ComplexUnitSphere m`. -/
instance instNeg (m : ℕ) : Neg (ComplexUnitSphere m) where
  neg z := ⟨-z.1, by simp [z.sum_normSq]⟩

@[simp, grind =] theorem neg_val {m : ℕ} (z : ComplexUnitSphere m) : (-z).1 = -z.1 := rfl

@[simp, grind =]
theorem neg_apply {m : ℕ} (z : ComplexUnitSphere m) (j : Fin m) : (-z).1 j = -z.1 j := rfl

/-- Continuity of antipodal negation on `ComplexUnitSphere m`. -/
theorem continuous_neg (m : ℕ) : Continuous (Neg.neg : ComplexUnitSphere m → ComplexUnitSphere m) :=
  Continuous.subtype_mk continuous_subtype_val.neg _

@[simp, grind =]
theorem neg_neg_self {m : ℕ} (z : ComplexUnitSphere m) : -(-z) = z := by ext j; simp

/-- Coordinatewise multiplication by $i \in \mathbb{C}$ on `ComplexUnitSphere m`. -/
noncomputable def mulI {m : ℕ} (z : ComplexUnitSphere m) : ComplexUnitSphere m :=
  ⟨fun j ↦ Complex.I * z.1 j, by simp [z.sum_normSq]⟩

theorem mulI_def {m : ℕ} (z : ComplexUnitSphere m) : (mulI z).1 = fun j ↦ Complex.I * z.1 j := rfl

@[simp, grind =] theorem mulI_apply {m : ℕ} (z : ComplexUnitSphere m) (j : Fin m) :
    (mulI z).1 j = Complex.I * z.1 j := rfl

/-- Continuity of `ComplexUnitSphere.mulI`. -/
theorem continuous_mulI {m : ℕ} : Continuous (mulI : ComplexUnitSphere m → ComplexUnitSphere m) :=
  Continuous.subtype_mk
    (continuous_pi fun j ↦ continuous_const.mul (continuous_apply j)) _

@[simp, grind =]
theorem mulI_neg {m : ℕ} (z : ComplexUnitSphere m) : mulI (-z) = -mulI z := by ext j; simp

/-- Applying `ComplexUnitSphere.mulI` twice yields antipodal negation $-z$. -/
@[simp, grind =] theorem mulI_mulI {m : ℕ} (z : ComplexUnitSphere m) : mulI (mulI z) = -z := by
  ext j; simp [← mul_assoc]

end ComplexUnitSphere

/-- The antipodal equivalence relation $z \sim_{\{\pm 1\}} w \iff z = w \lor z = -w$ on
`ComplexUnitSphere m`. -/
def complexAntipodalSetoid (m : ℕ) : Setoid (ComplexUnitSphere m) where
  r z w := z = w ∨ z = -w
  iseqv :=
    { refl := fun _ ↦ .inl rfl
      symm := by
        rintro z w (rfl | rfl)
        · exact .inl rfl
        · exact .inr (ComplexUnitSphere.neg_neg_self w).symm
      trans := by
        rintro x y z (rfl | rfl) (rfl | rfl)
        · exact .inl rfl
        · exact .inr rfl
        · exact .inr rfl
        · exact .inl (ComplexUnitSphere.neg_neg_self z) }

/-- Explicit relational formula for `complexAntipodalSetoid`. -/
@[simp, grind =] theorem complexAntipodalSetoid_rel {m : ℕ} {z w : ComplexUnitSphere m} :
    (complexAntipodalSetoid m).r z w ↔ z = w ∨ z = -w := Iff.rfl

/-- Odd-dimensional real projective space $\mathbb{RP}^{2m-1} := S(\mathbb{C}^m)/{\sim_{\{\pm 1\}}}$
equipped with its complex-structure free involution $[z] \mapsto [i z]$. -/
def RealProjectiveOdd (m : ℕ) : Type :=
  Quotient (complexAntipodalSetoid m)

namespace RealProjectiveOdd

/-- Quotient topology on `RealProjectiveOdd m`. -/
instance instTopologicalSpace (m : ℕ) : TopologicalSpace (RealProjectiveOdd m) :=
  inferInstanceAs (TopologicalSpace (Quotient (complexAntipodalSetoid m)))

/-- Compactness of `RealProjectiveOdd m`. -/
instance instCompactSpace (m : ℕ) : CompactSpace (RealProjectiveOdd m) :=
  inferInstanceAs (CompactSpace (Quotient (complexAntipodalSetoid m)))

/-- Quotient projection $S(\mathbb{C}^m) \to \mathbb{RP}^{2m-1}$. -/
def mk {m : ℕ} (z : ComplexUnitSphere m) : RealProjectiveOdd m :=
  Quotient.mk (complexAntipodalSetoid m) z

theorem mk_def {m : ℕ} (z : ComplexUnitSphere m) :
    mk z = Quotient.mk (complexAntipodalSetoid m) z := rfl

/-- Quotient induction principle for `RealProjectiveOdd m`. -/
@[elab_as_elim] theorem ind {m : ℕ} {motive : RealProjectiveOdd m → Prop}
    (h : ∀ z : ComplexUnitSphere m, motive (mk z)) (x : RealProjectiveOdd m) : motive x :=
  Quotient.ind h x

/-- Two unit vectors represent the same point of `RealProjectiveOdd m` iff they are equal or
antipodal. -/
@[simp, grind =] theorem mk_eq_mk_iff {m : ℕ} {z w : ComplexUnitSphere m} :
    mk z = mk w ↔ z = w ∨ z = -w := Quotient.eq

/-- The quotient projection `RealProjectiveOdd.mk` is an open quotient map. -/
theorem isOpenQuotientMap_mk {m : ℕ} :
    IsOpenQuotientMap (mk : ComplexUnitSphere m → RealProjectiveOdd m) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU ↦ ?_⟩
  change IsOpen (mk ⁻¹' (mk '' U))
  have hpre : mk ⁻¹' (mk '' U) = U ∪ (Neg.neg ⁻¹' U) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_image, mk_eq_mk_iff, Set.mem_union]
    constructor
    · rintro ⟨w, hw, rfl | rfl⟩
      · exact .inl hw
      · exact .inr (by simpa using hw)
    · rintro (hz | hnz)
      · exact ⟨z, hz, .inl rfl⟩
      · exact ⟨-z, hnz, .inr rfl⟩
  rw [hpre]
  exact hU.union (hU.preimage (ComplexUnitSphere.continuous_neg m))

/-- `RealProjectiveOdd.mk` is a quotient map. -/
theorem isQuotientMap_mk {m : ℕ} :
    Topology.IsQuotientMap (mk : ComplexUnitSphere m → RealProjectiveOdd m) :=
  isOpenQuotientMap_mk.isQuotientMap

/-- Continuity of `RealProjectiveOdd.mk`. -/
theorem continuous_mk {m : ℕ} : Continuous (mk : ComplexUnitSphere m → RealProjectiveOdd m) :=
  isOpenQuotientMap_mk.continuous

/-- `RealProjectiveOdd m` is a Hausdorff (`T2Space`) space. -/
instance instT2Space (m : ℕ) : T2Space (RealProjectiveOdd m) := by
  refine t2Space_quotient_of_isOpenQuotientMap_of_isClosed_rel (complexAntipodalSetoid m)
    isOpenQuotientMap_mk ?_
  exact (isClosed_eq continuous_fst continuous_snd).union
    (isClosed_eq continuous_fst ((ComplexUnitSphere.continuous_neg m).comp continuous_snd))

/-- Antipodal vectors define the same projective class in `RealProjectiveOdd m`. -/
@[simp, grind =] theorem mk_neg {m : ℕ} (z : ComplexUnitSphere m) : mk (-z) = mk z :=
  mk_eq_mk_iff.mpr (.inr rfl)

/-- The complex-structure involution $\tau_{\mathbb{C}}([z]) = [i z]$ on `RealProjectiveOdd m`. -/
noncomputable def involution {m : ℕ} : RealProjectiveOdd m → RealProjectiveOdd m :=
  Quotient.lift (fun z ↦ mk (ComplexUnitSphere.mulI z)) (by rintro z w (rfl | rfl) <;> simp)

/-- Evaluating `RealProjectiveOdd.involution` on `[z]` gives `[mulI z]`. -/
@[simp, grind =] theorem involution_mk {m : ℕ} (z : ComplexUnitSphere m) :
    involution (mk z) = mk (ComplexUnitSphere.mulI z) := rfl

/-- `RealProjectiveOdd.involution` is an involution ($\tau_{\mathbb{C}}^2 = \mathrm{id}$). -/
@[simp, grind =] theorem involution_involution {m : ℕ} (x : RealProjectiveOdd m) :
    involution (involution x) = x := by
  induction x using ind with
  | _ z => simp

/-- Continuity of `RealProjectiveOdd.involution`. -/
theorem continuous_involution {m : ℕ} :
    Continuous (involution : RealProjectiveOdd m → RealProjectiveOdd m) :=
  isQuotientMap_mk.continuous_iff.mpr (continuous_mk.comp ComplexUnitSphere.continuous_mulI)

/-- `RealProjectiveOdd.involution` has no fixed points. -/
theorem involution_ne_self {m : ℕ} (x : RealProjectiveOdd m) : involution x ≠ x := by
  induction x using ind with
  | _ z =>
    rw [involution_mk, ne_eq, mk_eq_mk_iff]
    obtain ⟨j, hj⟩ := z.exists_ne_zero
    rintro (heq | hneg)
    · have hcj : Complex.I * z.1 j = z.1 j := congrArg (fun u : ComplexUnitSphere m ↦ u.1 j) heq
      have hI : (Complex.I : ℂ) = 1 := mul_right_cancel₀ hj (hcj.trans (one_mul (z.1 j)).symm)
      have him := congrArg Complex.im hI
      norm_num at him
    · have hcj : Complex.I * z.1 j = -z.1 j := congrArg (fun u : ComplexUnitSphere m ↦ u.1 j) hneg
      have hI : (Complex.I : ℂ) = -1 := mul_right_cancel₀ hj (hcj.trans (neg_one_mul (z.1 j)).symm)
      have him := congrArg Complex.im hI
      norm_num at him

/-- Scalar action of `Multiplicative (ZMod 2)` on `RealProjectiveOdd m`. -/
noncomputable instance instSMulZMod2 (m : ℕ) :
    SMul (Multiplicative (ZMod 2)) (RealProjectiveOdd m) where
  smul g x := if g = 1 then x else involution x

/-- The identity element `1 : Multiplicative (ZMod 2)` acts trivially on `RealProjectiveOdd m`. -/
theorem one_smul_eq {m : ℕ} (x : RealProjectiveOdd m) : (1 : Multiplicative (ZMod 2)) • x = x := rfl

/-- The generator `Multiplicative.ofAdd 1` acts on `RealProjectiveOdd m` as `involution`. -/
@[simp, grind =] theorem gen_smul {m : ℕ} (x : RealProjectiveOdd m) :
    Multiplicative.ofAdd (1 : ZMod 2) • x = involution x :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h)

/-- Any non-identity element $g \neq 1$ of `Multiplicative (ZMod 2)` acts as `involution`. -/
theorem smul_of_ne_one {m : ℕ} {g : Multiplicative (ZMod 2)} (hg : g ≠ 1)
    (x : RealProjectiveOdd m) : g • x = involution x := by
  rw [eq_ofAdd_one_of_ne_one hg, gen_smul]

/-- Multiplicative action of `Multiplicative (ZMod 2)` on `RealProjectiveOdd m`. -/
noncomputable instance instMulActionZMod2 (m : ℕ) :
    MulAction (Multiplicative (ZMod 2)) (RealProjectiveOdd m) where
  one_smul := one_smul_eq
  mul_smul g₁ g₂ x := by exact mulAction_zmod2_of_involution involution_involution g₁ g₂ x

/-- Continuity of constant-element `Multiplicative (ZMod 2)` translations on
`RealProjectiveOdd m`. -/
instance instContinuousConstSMulZMod2 (m : ℕ) :
    ContinuousConstSMul (Multiplicative (ZMod 2)) (RealProjectiveOdd m) where
  continuous_const_smul g := by
    rcases eq_or_ne g 1 with rfl | hg
    · exact continuous_id
    · simpa [smul_of_ne_one hg] using continuous_involution

/-- Jointly continuous `Multiplicative (ZMod 2)` action on `RealProjectiveOdd m`. -/
instance instContinuousSMulZMod2 (m : ℕ) :
    ContinuousSMul (Multiplicative (ZMod 2)) (RealProjectiveOdd m) :=
  by exact continuousSMul_of_discrete_left _ _

/-- The `Multiplicative (ZMod 2)` action on `RealProjectiveOdd m` is free. -/
theorem isFreeAction_zmod2 (m : ℕ) :
    IsFreeAction (Multiplicative (ZMod 2)) (RealProjectiveOdd m) := by
  intro g x hgx
  by_contra hg
  rw [smul_of_ne_one hg] at hgx
  exact involution_ne_self x hgx

/-- The `Multiplicative (ZMod 2)` action on `RealProjectiveOdd m` is fixed-point-free. -/
theorem isFixedPointFreeAction_zmod2 (m : ℕ) :
    IsFixedPointFreeAction (Multiplicative (ZMod 2)) (RealProjectiveOdd m) :=
  have := nontrivial_zmod2
  (isFreeAction_zmod2 m).isFixedPointFreeAction

/-- `RealProjectiveOdd 0` is empty. -/
instance instIsEmptyZero : IsEmpty (RealProjectiveOdd 0) :=
  ⟨fun x ↦ by induction x using ind with | _ z => exact isEmptyElim z⟩

/-- `RealProjectiveOdd (m + 1)` is nonempty. -/
instance instNonemptySucc (m : ℕ) : Nonempty (RealProjectiveOdd (m + 1)) :=
  ⟨mk (ComplexUnitSphere.basisZero m)⟩

/-- `RealProjectiveOdd (m + 1)` is nontrivial. -/
instance instNontrivialSucc (m : ℕ) : Nontrivial (RealProjectiveOdd (m + 1)) :=
  ⟨⟨involution (mk (ComplexUnitSphere.basisZero m)), mk (ComplexUnitSphere.basisZero m),
    involution_ne_self _⟩⟩

end RealProjectiveOdd

/-! ### Quaternionic unit spheres $S(\mathbb{H}^k)$ and complex projective spaces
$\mathbb{CP}^{2k-1}$ -/

/-- The quaternionic unit sphere $S(\mathbb{H}^k) = \{q \in \mathbb{H}^k \mid \sum_r N(q_r) = 1\}$.
-/
def QuatUnitSphere (k : ℕ) : Type :=
  { q : Fin k → ℍ // ∑ r : Fin k, Quaternion.normSq (q r) = 1 }

namespace QuatUnitSphere

/-- Subspace topology on `QuatUnitSphere k`. -/
instance instTopologicalSpace (k : ℕ) : TopologicalSpace (QuatUnitSphere k) :=
  inferInstanceAs (TopologicalSpace { q : Fin k → ℍ // ∑ r : Fin k, Quaternion.normSq (q r) = 1 })

/-- Hausdorff separation on `QuatUnitSphere k`. -/
instance instT2Space (k : ℕ) : T2Space (QuatUnitSphere k) :=
  inferInstanceAs (T2Space { q : Fin k → ℍ // ∑ r : Fin k, Quaternion.normSq (q r) = 1 })

/-- `QuatUnitSphere k` is compact, being closed and bounded in `Fin k → ℍ`. -/
instance instCompactSpace (k : ℕ) : CompactSpace (QuatUnitSphere k) := by
  have : ProperSpace ℍ :=
    Quaternion.linearIsometryEquivTuple.lipschitzWith.properSpace
      Quaternion.linearIsometryEquivTuple.toHomeomorph.isProperMap
  exact compactSpace_of_sum_norm_sq_eq_one Quaternion.continuous_normSq fun a ↦ by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]

/-- Pointwise coordinate extensionality on `QuatUnitSphere k`. -/
@[ext] theorem ext {k : ℕ} {p q : QuatUnitSphere k} (h : ∀ r : Fin k, p.1 r = q.1 r) : p = q :=
  Subtype.ext (funext h)

/-- The reduced squared norms of coordinates of $q \in S(\mathbb{H}^k)$ sum to $1$. -/
@[simp] theorem sum_normSq {k : ℕ} (q : QuatUnitSphere k) :
    ∑ r : Fin k, Quaternion.normSq (q.1 r) = 1 := q.2

/-- Continuity of the ambient inclusion `QuatUnitSphere k → (Fin k → ℍ)`. -/
theorem continuous_val {k : ℕ} : Continuous (Subtype.val : QuatUnitSphere k → Fin k → ℍ) :=
  continuous_subtype_val

/-- Continuity of the $r$-th coordinate evaluation on `QuatUnitSphere k`. -/
theorem continuous_apply {k : ℕ} (r : Fin k) : Continuous (fun q : QuatUnitSphere k ↦ q.1 r) :=
  (_root_.continuous_apply r).comp continuous_subtype_val

/-- Every point on `QuatUnitSphere k` has at least one nonzero coordinate. -/
theorem exists_ne_zero {k : ℕ} (q : QuatUnitSphere k) : ∃ r : Fin k, q.1 r ≠ 0 := by
  by_contra! hall
  have hsum := q.sum_normSq
  simp [hall] at hsum

/-- `QuatUnitSphere 0` is empty. -/
instance instIsEmptyZero : IsEmpty (QuatUnitSphere 0) :=
  ⟨fun q ↦ by simpa using q.sum_normSq⟩

/-- Standard first basis vector $e_0 = (1, 0, \dots, 0) \in S(\mathbb{H}^{k+1})$. -/
noncomputable def basisZero (k : ℕ) : QuatUnitSphere (k + 1) :=
  ⟨Pi.single (0 : Fin (k + 1)) (1 : ℍ), by simp [Pi.single_apply]⟩

theorem basisZero_def (k : ℕ) : (basisZero k).1 = Pi.single (0 : Fin (k + 1)) (1 : ℍ) := rfl

@[simp, grind =] theorem basisZero_apply_zero (k : ℕ) : (basisZero k).1 0 = 1 := by simp [basisZero]

/-- `QuatUnitSphere (k + 1)` is nonempty. -/
instance instNonemptySucc (k : ℕ) : Nonempty (QuatUnitSphere (k + 1)) := ⟨basisZero k⟩

/-- Antipodal negation on `QuatUnitSphere k`. -/
instance instNeg (k : ℕ) : Neg (QuatUnitSphere k) where
  neg q := ⟨-q.1, by simp [q.sum_normSq]⟩

@[simp, grind =] theorem neg_val {k : ℕ} (q : QuatUnitSphere k) : (-q).1 = -q.1 := rfl

@[simp, grind =]
theorem neg_apply {k : ℕ} (q : QuatUnitSphere k) (r : Fin k) : (-q).1 r = -q.1 r := rfl

/-- Continuity of antipodal negation on `QuatUnitSphere k`. -/
theorem continuous_neg (k : ℕ) : Continuous (Neg.neg : QuatUnitSphere k → QuatUnitSphere k) :=
  Continuous.subtype_mk continuous_subtype_val.neg _

@[simp, grind =] theorem neg_neg_self {k : ℕ} (q : QuatUnitSphere k) : -(-q) = q :=
  ext fun _ ↦ neg_neg _

/-- Coordinatewise right multiplication by `quatJ` on `QuatUnitSphere k`. -/
def mulJ {k : ℕ} (q : QuatUnitSphere k) : QuatUnitSphere k :=
  ⟨fun r ↦ q.1 r * quatJ, by simp [q.sum_normSq]⟩

theorem mulJ_def {k : ℕ} (q : QuatUnitSphere k) : (mulJ q).1 = fun r ↦ q.1 r * quatJ := rfl

@[simp, grind =]
theorem mulJ_apply {k : ℕ} (q : QuatUnitSphere k) (r : Fin k) : (mulJ q).1 r = q.1 r * quatJ := rfl

/-- Continuity of `QuatUnitSphere.mulJ`. -/
theorem continuous_mulJ {k : ℕ} : Continuous (mulJ : QuatUnitSphere k → QuatUnitSphere k) :=
  Continuous.subtype_mk
    (continuous_pi fun r ↦ (continuous_apply r).mul continuous_const) _

@[simp, grind =] theorem mulJ_neg {k : ℕ} (q : QuatUnitSphere k) : mulJ (-q) = -mulJ q :=
  ext fun r ↦ neg_mul (q.1 r) quatJ

/-- Applying `QuatUnitSphere.mulJ` twice yields antipodal negation $-q$. -/
@[simp, grind =] theorem mulJ_mulJ {k : ℕ} (q : QuatUnitSphere k) : mulJ (mulJ q) = -q :=
  ext fun r ↦ by rw [mulJ_apply, mulJ_apply, mul_assoc, quatJ_mul_quatJ, mul_neg, mul_one]; rfl

/-- Coordinatewise right multiplication of $q \in S(\mathbb{H}^k)$ by an embedded unit complex
number $u \in U(1)$ (`Complex.normSq u = 1`). -/
def mulUnitCircle {k : ℕ} (q : QuatUnitSphere k) (u : ℂ) (hu : Complex.normSq u = 1) :
    QuatUnitSphere k :=
  ⟨fun r ↦ q.1 r * (u : ℍ), by
    have hnorm : Quaternion.normSq (u : ℍ) = 1 := by
      simpa [Quaternion.normSq_def', Complex.normSq_apply, sq] using hu
    simp [hnorm, q.sum_normSq]⟩

theorem mulUnitCircle_def {k : ℕ} (q : QuatUnitSphere k) (u : ℂ) (hu : Complex.normSq u = 1) :
    (mulUnitCircle q u hu).1 = fun r ↦ q.1 r * (u : ℍ) := rfl

@[simp, grind =]
theorem mulUnitCircle_apply {k : ℕ} (q : QuatUnitSphere k) (u : ℂ) (hu : Complex.normSq u = 1)
    (r : Fin k) :
    (mulUnitCircle q u hu).1 r = q.1 r * (u : ℍ) := rfl

end QuatUnitSphere

private lemma continuous_coeComplex_quat : Continuous (Quaternion.coeComplex : ℂ → ℍ) := by
  have htuple : Continuous (fun u : ℂ ↦ Quaternion.linearIsometryEquivTuple (u : ℍ)) := by
    rw [← (EuclideanSpace.equiv (Fin 4) ℝ).comp_continuous_iff, continuous_pi_iff]
    intro c
    fin_cases c
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact continuous_const
    · exact continuous_const
  exact Quaternion.linearIsometryEquivTuple.symm.continuous.comp htuple

/-- Right-$U(1)$ equivalence relation on `QuatUnitSphere k`: $p \sim_{U(1)} q$ iff there exists
$u \in \mathbb{C}$ with $|u|^2 = 1$ such that $q_r = p_r \iota_{\mathbb{C}}(u)$ for all
$r \in \mathrm{Fin}\,k$. -/
def quatU1Setoid (k : ℕ) : Setoid (QuatUnitSphere k) where
  r p q := ∃ u : ℂ, Complex.normSq u = 1 ∧ ∀ r : Fin k, q.1 r = p.1 r * (u : ℍ)
  iseqv :=
    { refl := fun p ↦ ⟨1, Complex.normSq_one, fun r ↦ by simp⟩
      symm := by
        rintro p q ⟨u, hu, hq⟩
        refine ⟨star u, by simpa using hu, fun r ↦ ?_⟩
        rw [hq r, mul_assoc, coeComplex_mul_star_eq_one hu, mul_one]
      trans := by
        rintro p q s ⟨u, hu, hq⟩ ⟨v, hv, hs⟩
        refine ⟨u * v, by rw [map_mul, hu, hv, mul_one], fun r ↦ ?_⟩
        rw [hs r, hq r, mul_assoc, Quaternion.coeComplex_mul] }

/-- Explicit relational formula for `quatU1Setoid`. -/
@[simp, grind =]
theorem quatU1Setoid_rel {k : ℕ} {p q : QuatUnitSphere k} : (quatU1Setoid k).r p q ↔
      ∃ u : ℂ, Complex.normSq u = 1 ∧ ∀ r : Fin k, q.1 r = p.1 r * (u : ℍ) := Iff.rfl

/-- Complex projective $(2k - 1)$-space $\mathbb{CP}^{2k-1} := S(\mathbb{H}^k)/{\sim_{U(1)}}$
realized as the right-$U(1)$ quotient of $S(\mathbb{H}^k)$ equipped with the quaternionic
involution $[q] \mapsto [q \mathbf{j}]$. -/
def ComplexProjectiveQuat (k : ℕ) : Type :=
  Quotient (quatU1Setoid k)

namespace ComplexProjectiveQuat

/-- Quotient topology on `ComplexProjectiveQuat k`. -/
instance instTopologicalSpace (k : ℕ) : TopologicalSpace (ComplexProjectiveQuat k) :=
  inferInstanceAs (TopologicalSpace (Quotient (quatU1Setoid k)))

/-- Compactness of `ComplexProjectiveQuat k`. -/
instance instCompactSpace (k : ℕ) : CompactSpace (ComplexProjectiveQuat k) :=
  inferInstanceAs (CompactSpace (Quotient (quatU1Setoid k)))

/-- Quotient projection $S(\mathbb{H}^k) \to \mathbb{CP}^{2k-1}$. -/
def mk {k : ℕ} (q : QuatUnitSphere k) : ComplexProjectiveQuat k :=
  Quotient.mk (quatU1Setoid k) q

theorem mk_def {k : ℕ} (q : QuatUnitSphere k) : mk q = Quotient.mk (quatU1Setoid k) q := rfl

/-- Quotient induction principle for `ComplexProjectiveQuat k`. -/
@[elab_as_elim] theorem ind {k : ℕ} {motive : ComplexProjectiveQuat k → Prop}
    (h : ∀ q : QuatUnitSphere k, motive (mk q)) (x : ComplexProjectiveQuat k) : motive x :=
  Quotient.ind h x

/-- Two quaternionic unit vectors represent the same point of `ComplexProjectiveQuat k` iff they
differ on the right by an embedded unit complex scalar $u \in U(1)$. -/
@[simp, grind =] theorem mk_eq_mk_iff {k : ℕ} {p q : QuatUnitSphere k} :
    mk p = mk q ↔ ∃ u : ℂ, Complex.normSq u = 1 ∧ ∀ r : Fin k, q.1 r = p.1 r * (u : ℍ) :=
  Quotient.eq

private def circleAct {k : ℕ} (u : Circle) (p : QuatUnitSphere k) : QuatUnitSphere k :=
  QuatUnitSphere.mulUnitCircle p u.1 (Circle.normSq_coe u)

private lemma continuous_circleAct_uncurry (k : ℕ) :
    Continuous (fun up : Circle × QuatUnitSphere k ↦ circleAct up.1 up.2) :=
  Continuous.subtype_mk
    (continuous_pi fun r ↦
      ((QuatUnitSphere.continuous_apply r).comp continuous_snd).mul
        (continuous_coeComplex_quat.comp (continuous_subtype_val.comp continuous_fst))) _

private lemma continuous_circleAct {k : ℕ} (u : Circle) :
    Continuous (circleAct u : QuatUnitSphere k → QuatUnitSphere k) :=
  (continuous_circleAct_uncurry k).comp (continuous_const.prodMk continuous_id)

/-- The quotient projection `ComplexProjectiveQuat.mk` is an open quotient map. -/
theorem isOpenQuotientMap_mk {k : ℕ} :
    IsOpenQuotientMap (mk : QuatUnitSphere k → ComplexProjectiveQuat k) := by
  refine ⟨Quotient.mk_surjective, continuous_quot_mk, fun U hU ↦ ?_⟩
  change IsOpen (mk ⁻¹' (mk '' U))
  have hpre : mk ⁻¹' (mk '' U) = ⋃ u : Circle, circleAct u ⁻¹' U := by
    ext q
    simp only [Set.mem_preimage, Set.mem_image, mk_eq_mk_iff, Set.mem_iUnion]
    constructor
    · rintro ⟨p, hp, u, hu, hq⟩
      let u' : Circle := mkCircleOfNormSq (u := star u) (by simpa using hu)
      have hp_eq : circleAct u' q = p := by
        apply QuatUnitSphere.ext
        intro r
        change q.1 r * ((star u : ℂ) : ℍ) = p.1 r
        rw [hq r, mul_assoc, coeComplex_mul_star_eq_one hu, mul_one]
      exact ⟨u', hp_eq.symm ▸ hp⟩
    · rintro ⟨u, hu⟩
      have hstar_norm : Complex.normSq (star u.1) = 1 := by simp
      refine ⟨circleAct u q, hu, star u.1, hstar_norm, fun r ↦ ?_⟩
      change q.1 r = (q.1 r * (u.1 : ℍ)) * ((star u.1 : ℂ) : ℍ)
      rw [mul_assoc, coeComplex_mul_star_eq_one (Circle.normSq_coe u), mul_one]
  rw [hpre]
  exact isOpen_iUnion fun u ↦ hU.preimage (continuous_circleAct u)

/-- `ComplexProjectiveQuat.mk` is a quotient map. -/
theorem isQuotientMap_mk {k : ℕ} :
    Topology.IsQuotientMap (mk : QuatUnitSphere k → ComplexProjectiveQuat k) :=
  isOpenQuotientMap_mk.isQuotientMap

/-- Continuity of `ComplexProjectiveQuat.mk`. -/
theorem continuous_mk {k : ℕ} : Continuous (mk : QuatUnitSphere k → ComplexProjectiveQuat k) :=
  isOpenQuotientMap_mk.continuous

/-- `ComplexProjectiveQuat k` is a Hausdorff (`T2Space`) space: the orbit graph is the continuous
image of the compact product `Circle × QuatUnitSphere k` in `QuatUnitSphere k × QuatUnitSphere k`.
-/
instance instT2Space (k : ℕ) : T2Space (ComplexProjectiveQuat k) := by
  refine t2Space_quotient_of_isOpenQuotientMap_of_isClosed_rel (quatU1Setoid k)
    isOpenQuotientMap_mk ?_
  let Φ : Circle × QuatUnitSphere k → QuatUnitSphere k × QuatUnitSphere k :=
    fun up ↦ (up.2, circleAct up.1 up.2)
  have hΦ_cont : Continuous Φ := continuous_snd.prodMk (continuous_circleAct_uncurry k)
  have hrange : Set.range Φ = { pq : QuatUnitSphere k × QuatUnitSphere k |
      (quatU1Setoid k).r pq.1 pq.2 } := by
    ext ⟨p, q⟩
    simp only [Set.mem_range, Φ, Prod.mk.injEq, quatU1Setoid_rel]
    constructor
    · rintro ⟨⟨u, p'⟩, rfl, rfl⟩
      exact ⟨u.1, Circle.normSq_coe u, fun _ ↦ rfl⟩
    · rintro ⟨u, hu, hq⟩
      exact ⟨(mkCircleOfNormSq hu, p), rfl, QuatUnitSphere.ext fun r ↦ (hq r).symm⟩
  rw [← hrange]
  exact (isCompact_range hΦ_cont).isClosed

/-- Antipodal negation $-q = q \cdot (-1)$ preserves projective classes in
`ComplexProjectiveQuat k`. -/
@[simp, grind =] theorem mk_neg {k : ℕ} (q : QuatUnitSphere k) : mk (-q) = mk q := by
  rw [mk_eq_mk_iff]
  refine ⟨-1, by simp, fun r ↦ ?_⟩
  have hneg1 : ((-1 : ℂ) : ℍ) = -1 := by ext <;> simp
  simp [hneg1]

/-- Right multiplication by $u \in U(1)$ preserves projective classes in `ComplexProjectiveQuat k`.
-/
@[simp, grind =]
theorem mk_mulUnitCircle {k : ℕ} (q : QuatUnitSphere k) (u : ℂ) (hu : Complex.normSq u = 1) :
    mk (QuatUnitSphere.mulUnitCircle q u hu) = mk q :=
  (mk_eq_mk_iff.mpr ⟨u, hu, fun _ ↦ rfl⟩).symm

/-- The quaternionic involution $\tau_{\mathbb{H}}([q]) = [q \mathbf{j}]$ on
`ComplexProjectiveQuat k`. -/
def involution {k : ℕ} : ComplexProjectiveQuat k → ComplexProjectiveQuat k :=
  Quotient.lift (fun q ↦ mk (QuatUnitSphere.mulJ q)) (by
    rintro p q ⟨u, hu, hq⟩
    rw [mk_eq_mk_iff]
    refine ⟨star u, by simpa using hu, fun r ↦ ?_⟩
    simp only [QuatUnitSphere.mulJ_apply, hq r, mul_assoc, coeComplex_mul_quatJ])

/-- Evaluating `ComplexProjectiveQuat.involution` on `[q]` gives `[mulJ q]`. -/
@[simp, grind =] theorem involution_mk {k : ℕ} (q : QuatUnitSphere k) :
    involution (mk q) = mk (QuatUnitSphere.mulJ q) := rfl

/-- `ComplexProjectiveQuat.involution` is an involution ($\tau_{\mathbb{H}}^2 = \mathrm{id}$). -/
@[simp, grind =] theorem involution_involution {k : ℕ} (x : ComplexProjectiveQuat k) :
    involution (involution x) = x := by
  induction x using ind with
  | _ q => simp

/-- Continuity of `ComplexProjectiveQuat.involution`. -/
theorem continuous_involution {k : ℕ} :
    Continuous (involution : ComplexProjectiveQuat k → ComplexProjectiveQuat k) :=
  isQuotientMap_mk.continuous_iff.mpr (continuous_mk.comp QuatUnitSphere.continuous_mulJ)

/-- `ComplexProjectiveQuat.involution` has no fixed points: if $[q \mathbf{j}] = [q]$, cancelling a
nonzero coordinate $q_r \in \mathbb{H}^\times$ forces $\mathbf{j} = \iota_{\mathbb{C}}(u)$,
contradicting $\mathrm{imJ}(\mathbf{j}) = 1 \neq 0 = \mathrm{imJ}(\iota_{\mathbb{C}}(u))$. -/
theorem involution_ne_self {k : ℕ} (x : ComplexProjectiveQuat k) : involution x ≠ x := by
  induction x using ind with
  | _ q =>
    rw [involution_mk, ne_eq, mk_eq_mk_iff]
    obtain ⟨r, hr⟩ := q.exists_ne_zero
    rintro ⟨u, _, hq⟩
    have hr_eq : q.1 r * (1 : ℍ) = q.1 r * (quatJ * (u : ℍ)) := by
      simpa [mul_assoc] using hq r
    have hju : (1 : ℍ) = quatJ * (u : ℍ) := mul_left_cancel₀ hr hr_eq
    have hre := congrArg (fun a : ℍ ↦ a.re) hju
    simp only [Quaternion.re_one, Quaternion.re_mul, quatJ_re, zero_mul, quatJ_imI, sub_zero,
      quatJ_imJ, Quaternion.imJ_coeComplex, mul_zero, quatJ_imK] at hre
    exact one_ne_zero hre

/-- Scalar action of `Multiplicative (ZMod 2)` on `ComplexProjectiveQuat k`. -/
instance instSMulZMod2 (k : ℕ) : SMul (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) where
  smul g x := if g = 1 then x else involution x

/-- The identity element `1 : Multiplicative (ZMod 2)` acts trivially on
`ComplexProjectiveQuat k`. -/
theorem one_smul_eq {k : ℕ} (x : ComplexProjectiveQuat k) :
    (1 : Multiplicative (ZMod 2)) • x = x := rfl

/-- The generator `Multiplicative.ofAdd 1` acts on `ComplexProjectiveQuat k` as `involution`. -/
@[simp, grind =] theorem gen_smul {k : ℕ} (x : ComplexProjectiveQuat k) :
    Multiplicative.ofAdd (1 : ZMod 2) • x = involution x :=
  ite_eq_right_iff.mpr fun h ↦ False.elim ((by decide : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1) h)

/-- Any non-identity element $g \neq 1$ of `Multiplicative (ZMod 2)` acts as `involution`. -/
theorem smul_of_ne_one {k : ℕ} {g : Multiplicative (ZMod 2)} (hg : g ≠ 1)
    (x : ComplexProjectiveQuat k) : g • x = involution x := by
  rw [eq_ofAdd_one_of_ne_one hg, gen_smul]

/-- Multiplicative action of `Multiplicative (ZMod 2)` on `ComplexProjectiveQuat k`. -/
instance instMulActionZMod2 (k : ℕ) :
    MulAction (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) where
  one_smul := one_smul_eq
  mul_smul g₁ g₂ x := by exact mulAction_zmod2_of_involution involution_involution g₁ g₂ x

/-- Continuity of constant-element `Multiplicative (ZMod 2)` translations on
`ComplexProjectiveQuat k`. -/
instance instContinuousConstSMulZMod2 (k : ℕ) :
    ContinuousConstSMul (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) where
  continuous_const_smul g := by
    rcases eq_or_ne g 1 with rfl | hg
    · exact continuous_id
    · simpa [smul_of_ne_one hg] using continuous_involution

/-- Jointly continuous `Multiplicative (ZMod 2)` action on `ComplexProjectiveQuat k`. -/
instance instContinuousSMulZMod2 (k : ℕ) :
    ContinuousSMul (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) :=
  by exact continuousSMul_of_discrete_left _ _

/-- The `Multiplicative (ZMod 2)` action on `ComplexProjectiveQuat k` is free. -/
theorem isFreeAction_zmod2 (k : ℕ) :
    IsFreeAction (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) := by
  intro g x hgx
  by_contra hg
  rw [smul_of_ne_one hg] at hgx
  exact involution_ne_self x hgx

/-- The `Multiplicative (ZMod 2)` action on `ComplexProjectiveQuat k` is fixed-point-free. -/
theorem isFixedPointFreeAction_zmod2 (k : ℕ) :
    IsFixedPointFreeAction (Multiplicative (ZMod 2)) (ComplexProjectiveQuat k) :=
  have := nontrivial_zmod2
  (isFreeAction_zmod2 k).isFixedPointFreeAction

/-- `ComplexProjectiveQuat 0` is empty. -/
instance instIsEmptyZero : IsEmpty (ComplexProjectiveQuat 0) :=
  ⟨fun x ↦ by induction x using ind with | _ q => exact isEmptyElim q⟩

/-- `ComplexProjectiveQuat (k + 1)` is nonempty. -/
instance instNonemptySucc (k : ℕ) : Nonempty (ComplexProjectiveQuat (k + 1)) :=
  ⟨mk (QuatUnitSphere.basisZero k)⟩

/-- `ComplexProjectiveQuat (k + 1)` is nontrivial. -/
instance instNontrivialSucc (k : ℕ) : Nontrivial (ComplexProjectiveQuat (k + 1)) :=
  ⟨⟨involution (mk (QuatUnitSphere.basisZero k)), mk (QuatUnitSphere.basisZero k),
    involution_ne_self _⟩⟩

end ComplexProjectiveQuat
