/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.VectorBundle.Basic

import Mathlib.Analysis.Normed.Operator.Prod

/-!
# Equatorial Clutching on Spheres and the Quaternionic Hopf Bundle

This module develops the two-hemisphere equatorial clutching construction for topological real
vector bundles over spheres $S^n \subset \mathbb{R}^{n+1}$ and constructs the nontrivial
quaternionic Hopf clutching bundle on $S^4$, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Open Hemisphere Cover**: the north-pole and south-pole complement charts
   `sphereHemisphereOpen n false` ($x_0 < 1$) and `sphereHemisphereOpen n true` ($-1 < x_0$),
   together with openness, the canonical chart selector `sphereHemisphereIndex`, and the union
   identity $U_{\mathrm{false}} \cup U_{\mathrm{true}} = S^n$.
2. **Equatorial Clutching Data**: the bundled clutching structure `SphereClutching n F` of
   mutually inverse continuous linear maps on $U_{\mathrm{false}} \cap U_{\mathrm{true}}$, its
   `Bool`-indexed cocycle `SphereClutching.coordChange`, the induced `VectorBundleCore`
   (`SphereClutching.toVectorBundleCore`), and operations `SphereClutching.trivial`,
   `SphereClutching.symm`, and `SphereClutching.whitneySum`.
3. **Quaternionic Hopf Bundle on $S^4$**: left Hamilton multiplication `quatLeftCLM` on
   `EuclideanSpace ℝ (Fin 4)` via `quatUnitI`, `quatUnitJ`, `quatUnitK`, conjugate-multiplication
   identities, the equatorial norm identity on $S^4$, and the nontrivial clutching
   `quatHopfClutching` witnessing `Nontrivial (SphereClutching 4 (EuclideanSpace ℝ (Fin 4)))`.

## Main definitions

* `PaperLib.Topology.VectorBundle.sphereHemisphereOpen`,
  `PaperLib.Topology.VectorBundle.sphereHemisphereIndex`:
  two-chart open hemisphere cover of $S^n$ and canonical chart selector.
* `PaperLib.Topology.VectorBundle.SphereClutching`,
  `PaperLib.Topology.VectorBundle.SphereClutching.coordChange`,
  `PaperLib.Topology.VectorBundle.SphereClutching.toVectorBundleCore`:
  equatorial clutching data over $S^n$ and the induced `VectorBundleCore`.
* `PaperLib.Topology.VectorBundle.SphereClutching.trivial`,
  `PaperLib.Topology.VectorBundle.SphereClutching.symm`,
  `PaperLib.Topology.VectorBundle.SphereClutching.whitneySum`:
  trivial, opposite, and Whitney sum equatorial clutchings.
* `PaperLib.Topology.VectorBundle.quatUnitI`, `PaperLib.Topology.VectorBundle.quatUnitJ`,
  `PaperLib.Topology.VectorBundle.quatUnitK`, `PaperLib.Topology.VectorBundle.quatLeftCLM`,
  `PaperLib.Topology.VectorBundle.quatHopfClutching`:
  Hamilton unit operators, left quaternion multiplication, and the quaternionic Hopf clutching on
  $S^4$.

## Main results

* `PaperLib.Topology.VectorBundle.isOpen_sphereHemisphereOpen`,
  `PaperLib.Topology.VectorBundle.mem_sphereHemisphereOpen_index`,
  `PaperLib.Topology.VectorBundle.sphereHemisphereOpen_union`:
  openness and covering properties of the hemisphere cover of $S^n$.
* `PaperLib.Topology.VectorBundle.SphereClutching.toVectorBundleCore_baseSet`,
  `PaperLib.Topology.VectorBundle.SphereClutching.toVectorBundleCore_localTriv_baseSet`,
  `PaperLib.Topology.VectorBundle.SphereClutching.toVectorBundleCore_coordChange`:
  chart and transition characterizations for `SphereClutching.toVectorBundleCore`.
* `PaperLib.Topology.VectorBundle.quatLeftCLM_conj_left`,
  `PaperLib.Topology.VectorBundle.quatLeftCLM_conj_right`,
  `PaperLib.Topology.VectorBundle.sum_last_four_sq_sphere4`,
  `PaperLib.Topology.VectorBundle.one_sub_sq_ne_zero_of_mem_sphereHemisphereOpen_inter`:
  quaternionic norm-conjugation identities and equatorial nonvanishing on $S^4$.
* `PaperLib.Topology.VectorBundle.quatHopfClutching_ne_trivial`,
  `PaperLib.Topology.VectorBundle.instNontrivialSphereClutchingFour`:
  nontriviality of the quaternionic Hopf clutching and of
  `SphereClutching 4 (EuclideanSpace ℝ (Fin 4))`.

## References

* D. Husemoller, *Fibre Bundles*, 3rd ed., Graduate Texts in Mathematics, vol. 20, Springer, 1994,
  `doi:10.1007/978-1-4757-2261-1`.
* J. W. Milnor and J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies, vol. 76,
  Princeton University Press, 1974, `doi:10.1515/9781400881826`, ISBN `0-691-08122-0`.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, ISBN `0-521-79540-0`.

## Tags

vector bundle, clutching construction, sphere, quaternionic Hopf bundle
-/

public section

noncomputable section

namespace PaperLib.Topology.VectorBundle

/-! ### Open hemisphere cover and equatorial clutching on spheres -/

/-- Two-chart open hemisphere cover of $S^n \subset \mathbb{R}^{n+1}$ indexed by `Bool`:
$U_{\mathrm{false}} = \{x \in S^n \mid x_0 < 1\}$ (north-pole complement) and
$U_{\mathrm{true}} = \{x \in S^n \mid -1 < x_0\}$ (south-pole complement). -/
@[expose]
def sphereHemisphereOpen (n : ℕ) :
    Bool → Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  | false => {x | x.1.ofLp 0 < 1}
  | true => {x | -1 < x.1.ofLp 0}

/-- Membership characterization for the north-pole complement chart $U_{\mathrm{false}}$. -/
@[simp, grind =]
theorem mem_sphereHemisphereOpen_false {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    x ∈ sphereHemisphereOpen n false ↔ x.1.ofLp 0 < 1 := Iff.rfl

/-- Membership characterization for the south-pole complement chart $U_{\mathrm{true}}$. -/
@[simp, grind =]
theorem mem_sphereHemisphereOpen_true {n : ℕ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1} :
    x ∈ sphereHemisphereOpen n true ↔ -1 < x.1.ofLp 0 := Iff.rfl

/-- Openness of both hemispheres `sphereHemisphereOpen n b` on $S^n$. -/
theorem isOpen_sphereHemisphereOpen (n : ℕ) (b : Bool) : IsOpen (sphereHemisphereOpen n b) := by
  cases b
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt continuous_const (by fun_prop)

/-- Canonical hemisphere chart selector on $S^n$, choosing `true` ($U_{\mathrm{true}}$) when
$x_0 \ge 0$ and `false` ($U_{\mathrm{false}}$) when $x_0 < 0$. -/
@[expose]
def sphereHemisphereIndex (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) : Bool :=
  decide (0 ≤ x.1.ofLp 0)

/-- Every point $x \in S^n$ lies in its selected hemisphere chart
`sphereHemisphereOpen n (sphereHemisphereIndex n x)`. -/
theorem mem_sphereHemisphereOpen_index (n : ℕ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    x ∈ sphereHemisphereOpen n (sphereHemisphereIndex n x) := by
  dsimp only [sphereHemisphereIndex]
  by_cases h : 0 ≤ x.1.ofLp 0
  · rw [decide_eq_true h, mem_sphereHemisphereOpen_true]; linarith
  · rw [decide_eq_false h, mem_sphereHemisphereOpen_false]; linarith

/-- The two open hemispheres $U_{\mathrm{false}}$ and $U_{\mathrm{true}}$ cover $S^n$. -/
theorem sphereHemisphereOpen_union (n : ℕ) :
    sphereHemisphereOpen n false ∪ sphereHemisphereOpen n true = Set.univ := by
  ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
  by_cases h : 0 ≤ x.1.ofLp 0
  · exact Or.inr (by rw [mem_sphereHemisphereOpen_true]; linarith)
  · exact Or.inl (by rw [mem_sphereHemisphereOpen_false]; linarith)

/-- Equatorial clutching data on $S^n$ with normed $\mathbb{R}$-space fiber $F$, gluing trivial
hemisphere bundles over $U_{\mathrm{false}} = \{x_0 < 1\}$ and
$U_{\mathrm{true}} = \{-1 < x_0\}$ along continuous pointwise inverse linear operators on the
equatorial band $U_{\mathrm{false}} \cap U_{\mathrm{true}}$. -/
@[ext]
structure SphereClutching (n : ℕ) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] where
  /-- Transition operator $g_{01} : S^n \to \mathcal{L}_{\mathbb{R}}(F, F)$ from
  $U_{\mathrm{false}}$ to $U_{\mathrm{true}}$. -/
  toFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (F →L[ℝ] F)
  /-- Inverse transition operator $g_{10} : S^n \to \mathcal{L}_{\mathbb{R}}(F, F)$ from
  $U_{\mathrm{true}}$ to $U_{\mathrm{false}}$. -/
  invFun : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (F →L[ℝ] F)
  /-- Continuity of `toFun` on the equatorial overlap
  $U_{\mathrm{false}} \cap U_{\mathrm{true}}$. -/
  continuousOn_toFun :
    ContinuousOn toFun (sphereHemisphereOpen n false ∩ sphereHemisphereOpen n true)
  /-- Continuity of `invFun` on the equatorial overlap
  $U_{\mathrm{false}} \cap U_{\mathrm{true}}$. -/
  continuousOn_invFun :
    ContinuousOn invFun (sphereHemisphereOpen n false ∩ sphereHemisphereOpen n true)
  /-- Left-inverse law $g_{10}(x)(g_{01}(x)(v)) = v$ on
  $U_{\mathrm{false}} \cap U_{\mathrm{true}}$. -/
  left_inv_on : ∀ x ∈ sphereHemisphereOpen n false ∩ sphereHemisphereOpen n true,
    ∀ v : F, invFun x (toFun x v) = v
  /-- Right-inverse law $g_{01}(x)(g_{10}(x)(v)) = v$ on
  $U_{\mathrm{false}} \cap U_{\mathrm{true}}$. -/
  right_inv_on : ∀ x ∈ sphereHemisphereOpen n false ∩ sphereHemisphereOpen n true,
    ∀ v : F, toFun x (invFun x v) = v

namespace SphereClutching

variable {n : ℕ} {F F₁ F₂ : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]

/-- Coordinate-change cocycle on `Bool` induced by `c : SphereClutching n F`. -/
@[expose]
def coordChange (c : SphereClutching n F) :
    Bool → Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → (F →L[ℝ] F)
  | false, false => fun _ ↦ ContinuousLinearMap.id ℝ F
  | false, true => c.toFun
  | true, false => c.invFun
  | true, true => fun _ ↦ ContinuousLinearMap.id ℝ F

/-- Self-transition `c.coordChange false false` is the identity operator on $F$. -/
@[simp, grind =]
theorem coordChange_false_false (c : SphereClutching n F)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    c.coordChange false false x = ContinuousLinearMap.id ℝ F := rfl

/-- Transition `c.coordChange false true` equals `c.toFun`. -/
@[simp, grind =]
theorem coordChange_false_true (c : SphereClutching n F)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    c.coordChange false true x = c.toFun x := rfl

/-- Transition `c.coordChange true false` equals `c.invFun`. -/
@[simp, grind =]
theorem coordChange_true_false (c : SphereClutching n F)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    c.coordChange true false x = c.invFun x := rfl

/-- Self-transition `c.coordChange true true` is the identity operator on $F$. -/
@[simp, grind =]
theorem coordChange_true_true (c : SphereClutching n F)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    c.coordChange true true x = ContinuousLinearMap.id ℝ F := rfl

/-- Canonical `Bool`-indexed `VectorBundleCore` over $S^n$ obtained by clutching two trivial
hemisphere bundles along `c : SphereClutching n F`. -/
@[expose]
def toVectorBundleCore (c : SphereClutching n F) :
    VectorBundleCore ℝ (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) F Bool where
  baseSet := sphereHemisphereOpen n
  isOpen_baseSet := isOpen_sphereHemisphereOpen n
  indexAt := sphereHemisphereIndex n
  mem_baseSet_at := mem_sphereHemisphereOpen_index n
  coordChange := c.coordChange
  coordChange_self b _ _ _ := by cases b <;> rfl
  continuousOn_coordChange i j := by
    cases i <;> cases j
    · exact continuousOn_const
    · exact c.continuousOn_toFun
    · rw [Set.inter_comm]; exact c.continuousOn_invFun
    · exact continuousOn_const
  coordChange_comp i j k x hx v := by
    cases i <;> cases j <;> cases k <;> first
      | rfl
      | exact c.left_inv_on x ⟨hx.1.1, hx.1.2⟩ v
      | exact c.right_inv_on x ⟨hx.1.2, hx.1.1⟩ v

/-- Base chart set of `c.toVectorBundleCore` at hemisphere index `b`. -/
@[grind =]
theorem toVectorBundleCore_baseSet (c : SphereClutching n F) (b : Bool) :
    c.toVectorBundleCore.baseSet b = sphereHemisphereOpen n b := rfl

/-- Base set of the local trivialization of `c.toVectorBundleCore` at index `b`. -/
@[simp, grind =]
theorem toVectorBundleCore_localTriv_baseSet (c : SphereClutching n F) (b : Bool) :
    (c.toVectorBundleCore.localTriv b).baseSet = sphereHemisphereOpen n b := rfl

/-- Coordinate change of `c.toVectorBundleCore` agrees with `c.coordChange`. -/
@[simp, grind =]
theorem toVectorBundleCore_coordChange (c : SphereClutching n F) (i j : Bool)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    c.toVectorBundleCore.coordChange i j x = c.coordChange i j x := rfl

variable (n F) in
/-- Trivial equatorial clutching on $S^n$ with fiber $F$. -/
@[expose]
def trivial : SphereClutching n F where
  toFun _ := ContinuousLinearMap.id ℝ F
  invFun _ := ContinuousLinearMap.id ℝ F
  continuousOn_toFun := continuousOn_const
  continuousOn_invFun := continuousOn_const
  left_inv_on _ _ _ := rfl
  right_inv_on _ _ _ := rfl

/-- Forward transition map of `SphereClutching.trivial n F` is the identity. -/
@[simp, grind =]
theorem trivial_toFun (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (trivial n F).toFun x = ContinuousLinearMap.id ℝ F := rfl

/-- Inverse transition map of `SphereClutching.trivial n F` is the identity. -/
@[simp, grind =]
theorem trivial_invFun (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (trivial n F).invFun x = ContinuousLinearMap.id ℝ F := rfl

/-- Orientation-reversed equatorial clutching swapping `toFun` and `invFun`. -/
@[expose, simps]
def symm (c : SphereClutching n F) : SphereClutching n F where
  toFun := c.invFun
  invFun := c.toFun
  continuousOn_toFun := c.continuousOn_invFun
  continuousOn_invFun := c.continuousOn_toFun
  left_inv_on := c.right_inv_on
  right_inv_on := c.left_inv_on

/-- Double orientation reversal is the identity: `c.symm.symm = c`. -/
@[simp, grind =]
theorem symm_symm (c : SphereClutching n F) : c.symm.symm = c := rfl

/-- Whitney direct sum $c_1 \oplus c_2$ of two equatorial clutchings over $S^n$. -/
@[expose, simps]
def whitneySum (c₁ : SphereClutching n F₁) (c₂ : SphereClutching n F₂) :
    SphereClutching n (F₁ × F₂) where
  toFun x := (c₁.toFun x).prodMap (c₂.toFun x)
  invFun x := (c₁.invFun x).prodMap (c₂.invFun x)
  continuousOn_toFun := by
    exact (ContinuousLinearMap.prodMapL ℝ F₁ F₁ F₂ F₂).continuous.comp_continuousOn
      (c₁.continuousOn_toFun.prodMk c₂.continuousOn_toFun)
  continuousOn_invFun := by
    exact (ContinuousLinearMap.prodMapL ℝ F₁ F₁ F₂ F₂).continuous.comp_continuousOn
      (c₁.continuousOn_invFun.prodMk c₂.continuousOn_invFun)
  left_inv_on x hx v := Prod.ext (c₁.left_inv_on x hx v.1) (c₂.left_inv_on x hx v.2)
  right_inv_on x hx v := Prod.ext (c₁.right_inv_on x hx v.1) (c₂.right_inv_on x hx v.2)

end SphereClutching

/-! ### Quaternionic left multiplication and the Hopf bundle on $S^4$ -/

/-- Continuous $\mathbb{R}$-linear Hamilton unit $\mathbf{i}$ on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose]
def quatUnitI : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-EuclideanSpace.proj 1, EuclideanSpace.proj 0,
      -EuclideanSpace.proj 3, EuclideanSpace.proj 2])

/-- Continuous $\mathbb{R}$-linear Hamilton unit $\mathbf{j}$ on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose]
def quatUnitJ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-EuclideanSpace.proj 2, EuclideanSpace.proj 3,
      EuclideanSpace.proj 0, -EuclideanSpace.proj 1])

/-- Continuous $\mathbb{R}$-linear Hamilton unit $\mathbf{k}$ on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose]
def quatUnitK : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-EuclideanSpace.proj 3, -EuclideanSpace.proj 2,
      EuclideanSpace.proj 1, EuclideanSpace.proj 0])

/-- Continuous $\mathbb{R}$-linear left Hamilton quaternion multiplication by
$q_0 + q_1 \mathbf{i} + q_2 \mathbf{j} + q_3 \mathbf{k}$ on `EuclideanSpace ℝ (Fin 4)`. -/
@[expose]
def quatLeftCLM (q₀ q₁ q₂ q₃ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  q₀ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4)) +
    q₁ • quatUnitI + q₂ • quatUnitJ + q₃ • quatUnitK

/-- Left multiplication by the zero quaternion vanishes. -/
@[simp, grind =]
theorem quatLeftCLM_zero : quatLeftCLM 0 0 0 0 = 0 := by
  ext v i; simp [quatLeftCLM]

/-- Conjugate-multiplication identity
$\overline{q}(q v) = (q_0^2 + q_1^2 + q_2^2 + q_3^2) v$ on `EuclideanSpace ℝ (Fin 4)`. -/
theorem quatLeftCLM_conj_left (q₀ q₁ q₂ q₃ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    quatLeftCLM q₀ (-q₁) (-q₂) (-q₃) (quatLeftCLM q₀ q₁ q₂ q₃ v) =
      (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) • v := by
  ext i
  fin_cases i <;>
    simp only [quatLeftCLM, quatUnitI, Fin.isValue, quatUnitJ, quatUnitK,
      add_apply, smul_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_pi', ContinuousLinearEquiv.coe_coe,
      PiLp.continuousLinearEquiv_symm_apply, smul_add, map_add, map_smul, smul_eq_mul, neg_smul,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
      Matrix.cons_val_zero, neg_apply, PiLp.proj_apply, mul_neg,
      PiLp.neg_apply, Matrix.cons_val_one, neg_neg, Matrix.cons_val] <;>
    ring

/-- Multiplication-conjugate identity
$q(\overline{q} v) = (q_0^2 + q_1^2 + q_2^2 + q_3^2) v$ on `EuclideanSpace ℝ (Fin 4)`. -/
theorem quatLeftCLM_conj_right (q₀ q₁ q₂ q₃ : ℝ) (v : EuclideanSpace ℝ (Fin 4)) :
    quatLeftCLM q₀ q₁ q₂ q₃ (quatLeftCLM q₀ (-q₁) (-q₂) (-q₃) v) =
      (q₀ ^ 2 + q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) • v := by
  simpa using quatLeftCLM_conj_left q₀ (-q₁) (-q₂) (-q₃) v

/-- On $S^4 \subset \mathbb{R}^5$, the squared norm of the last four coordinates equals
$1 - x_0^2$. -/
theorem sum_last_four_sq_sphere4 (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    (x.1.ofLp 1) ^ 2 + (x.1.ofLp 2) ^ 2 + (x.1.ofLp 3) ^ 2 + (x.1.ofLp 4) ^ 2 =
      1 - (x.1.ofLp 0) ^ 2 := by
  have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsq : ∑ i : Fin 5, (x.1.ofLp i) ^ 2 = 1 := by
    simpa [hn] using (PiLp.norm_sq_eq_of_L2 (fun _ : Fin 5 ↦ ℝ) x.1).symm
  rw [Fin.sum_univ_five] at hsq; linarith

/-- On the equatorial overlap $U_{\mathrm{false}} \cap U_{\mathrm{true}} \subset S^4$,
$1 - x_0^2 \neq 0$. -/
theorem one_sub_sq_ne_zero_of_mem_sphereHemisphereOpen_inter
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1}
    (hx : x ∈ sphereHemisphereOpen 4 false ∩ sphereHemisphereOpen 4 true) :
    1 - (x.1.ofLp 0) ^ 2 ≠ 0 := by
  rcases hx with ⟨h0, h1⟩
  rw [mem_sphereHemisphereOpen_false] at h0; rw [mem_sphereHemisphereOpen_true] at h1; nlinarith

/-- Quaternionic Hopf equatorial clutching on $S^4$ with fiber `EuclideanSpace ℝ (Fin 4)`,
constructing the rank-$4$ tautological bundle over $\mathbb{HP}^1 \cong S^4$. -/
@[expose]
def quatHopfClutching : SphereClutching 4 (EuclideanSpace ℝ (Fin 4)) where
  toFun x := quatLeftCLM (x.1.ofLp 1) (x.1.ofLp 2) (x.1.ofLp 3) (x.1.ofLp 4)
  invFun x := (1 - (x.1.ofLp 0) ^ 2)⁻¹ •
    quatLeftCLM (x.1.ofLp 1) (-x.1.ofLp 2) (-x.1.ofLp 3) (-x.1.ofLp 4)
  continuousOn_toFun := by
    refine Continuous.continuousOn ?_
    dsimp only [quatLeftCLM]
    fun_prop
  continuousOn_invFun := by
    have hden : Continuous (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 ↦
        1 - (x.1.ofLp 0) ^ 2) := by fun_prop
    refine ContinuousOn.smul
      (ContinuousOn.inv₀ hden.continuousOn fun _ hx ↦
        one_sub_sq_ne_zero_of_mem_sphereHemisphereOpen_inter hx)
      (Continuous.continuousOn ?_)
    dsimp only [quatLeftCLM]
    fun_prop
  left_inv_on x hx v := by
    rw [smul_apply, quatLeftCLM_conj_left, sum_last_four_sq_sphere4, smul_smul,
      inv_mul_cancel₀ (one_sub_sq_ne_zero_of_mem_sphereHemisphereOpen_inter hx), one_smul]
  right_inv_on x hx v := by
    rw [smul_apply, map_smul, quatLeftCLM_conj_right, sum_last_four_sq_sphere4,
      smul_smul, inv_mul_cancel₀ (one_sub_sq_ne_zero_of_mem_sphereHemisphereOpen_inter hx),
      one_smul]

/-- Forward transition map of `quatHopfClutching` at $x \in S^4$. -/
@[simp, grind =]
theorem quatHopfClutching_toFun
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :
    quatHopfClutching.toFun x =
      quatLeftCLM (x.1.ofLp 1) (x.1.ofLp 2) (x.1.ofLp 3) (x.1.ofLp 4) := rfl

/-- `quatHopfClutching` is distinct from `SphereClutching.trivial 4 (EuclideanSpace ℝ (Fin 4))`
(at $e_2 \in U_{\mathrm{false}} \cap U_{\mathrm{true}} \subset S^4$ it acts as
$\mathbf{i} \neq \mathrm{id}$). -/
theorem quatHopfClutching_ne_trivial :
    quatHopfClutching ≠ SphereClutching.trivial 4 (EuclideanSpace ℝ (Fin 4)) := fun h ↦ by
  let e₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1 := ⟨EuclideanSpace.single 2 1, by simp⟩
  have heq : (quatHopfClutching.toFun e₂ (EuclideanSpace.single 0 1)).ofLp 1 =
      ((SphereClutching.trivial 4 (EuclideanSpace ℝ (Fin 4))).toFun e₂
        (EuclideanSpace.single 0 1)).ofLp 1 := by rw [h]
  simp [quatLeftCLM, quatUnitI, quatUnitJ, quatUnitK, e₂] at heq

/-- Nontriviality of `SphereClutching 4 (EuclideanSpace ℝ (Fin 4))`. -/
instance instNontrivialSphereClutchingFour :
    Nontrivial (SphereClutching 4 (EuclideanSpace ℝ (Fin 4))) :=
  ⟨⟨quatHopfClutching, SphereClutching.trivial 4 (EuclideanSpace ℝ (Fin 4)),
    quatHopfClutching_ne_trivial⟩⟩

end PaperLib.Topology.VectorBundle
