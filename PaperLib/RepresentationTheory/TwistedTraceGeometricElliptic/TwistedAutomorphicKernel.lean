module

public import PaperLib.GroupTheory.ArithmeticLattice.Cocompact
public import PaperLib.MeasureTheory.Group.BorelFundamentalDomain
public import PaperLib.NumberTheory.LanglandsTrace.AdelicParabolic.BlockParabolic
public import TauCeti.Topology.Algebra.Group.ContinuousAut.Basic

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.Algebra.IsUniformGroup.DiscreteSubgroup

/-!
# Twisted Conjugacy, Compact Fundamental Domains, and Twisted Automorphic Kernels

For a topological group $G$, a discrete subgroup $\Gamma \le G$, and a continuous group
automorphism $\theta \in \mathrm{Aut}_{\mathrm{cont}}(G)$ satisfying $\theta(\Gamma) = \Gamma$,
this module establishes the foundational geometric machinery for the twisted Arthur–Selberg trace
formula under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Twisted conjugacy, centralizers, and cyclic norm cocycles**:
   `AutomorphicForm.IsTwistedConjugate`, `AutomorphicForm.TwistedConjClasses`,
   `AutomorphicForm.twistedCentralizer`, `AutomorphicForm.twistedOrbitEquiv`, and the cyclic
   norm map `AutomorphicForm.twistedNormPow` satisfying
   $N_r(g^{-1} \gamma \theta(g)) = g^{-1} N_r(\gamma) g$ whenever $\theta^r = \mathrm{id}$.
2. **Non-abelian compact strict fundamental domains and right-coset bridge**: generalizes
   `exists_strict_compact_fundamentalDomain` from commutative to arbitrary non-commutative locally
   compact Hausdorff groups (`AutomorphicForm.exists_strict_compact_fundamentalDomain_noncomm`), and
   bridges `AutomorphicForm.RightCosetQuotient` with `MeasureTheory.RightCosetQuotient`.
3. **Twisted automorphic kernels and integral unfolding**: defines
   $K_{f,\theta}(x, y) = \sum_{\gamma \in \Gamma} f(x^{-1}\gamma\theta(y))$ via
   `AutomorphicForm.twistedAutomorphicKernel`, proves compact-support finiteness, joint continuity,
   left $\Gamma \times \Gamma$-invariance, and Haar-measure unfolding for twisted right convolution
   $\int_G f(z)\,\varphi(\theta^{-1}(x z))\,\mathrm{d}\mu_G(z)$ against $K_{f,\theta}$.
4. **Non-degenerate discrete reflection witness**: an explicit $\mathbb{Z}$-lattice reflection
   witness distinguishing twisted and untwisted kernels and verifying nontrivial twisted
   centralizers.
-/

public section
noncomputable section

open Topology
open scoped BigOperators Pointwise

namespace AutomorphicForm

universe u v

/-! ### 1. Twisted Conjugacy, Twisted Centralizers, and Cyclic Norm Cocycles -/

section TwistedConjugacy
variable {G : Type u} [Group G] (θ : G ≃* G)

/-- Two elements $x, y \in G$ are **$\theta$-twisted conjugate** when $y = g^{-1} x \theta(g)$ for
some $g \in G$. -/
def IsTwistedConjugate (x y : G) : Prop := ∃ g : G, g⁻¹ * x * θ g = y

/-- Unfolding formula for `AutomorphicForm.IsTwistedConjugate`. -/
theorem isTwistedConjugate_def (x y : G) :
    IsTwistedConjugate θ x y = ∃ g : G, g⁻¹ * x * θ g = y := by rfl

/-- Characterization of `AutomorphicForm.IsTwistedConjugate`. -/
@[simp, grind =]
theorem isTwistedConjugate_iff (x y : G) :
    IsTwistedConjugate θ x y ↔ ∃ g : G, g⁻¹ * x * θ g = y := Iff.rfl

/-- Reflexivity of $\theta$-twisted conjugacy. -/
theorem IsTwistedConjugate.refl (x : G) : IsTwistedConjugate θ x x :=
  ⟨1, by simp⟩

/-- Symmetry of $\theta$-twisted conjugacy. -/
theorem IsTwistedConjugate.symm {x y : G} (h : IsTwistedConjugate θ x y) :
    IsTwistedConjugate θ y x := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g⁻¹, ?_⟩
  simp only [inv_inv, map_inv]
  group

/-- Transitivity of $\theta$-twisted conjugacy. -/
theorem IsTwistedConjugate.trans {x y z : G}
    (h₁₂ : IsTwistedConjugate θ x y) (h₂₃ : IsTwistedConjugate θ y z) :
    IsTwistedConjugate θ x z := by
  obtain ⟨g₁, rfl⟩ := h₁₂
  obtain ⟨g₂, rfl⟩ := h₂₃
  refine ⟨g₁ * g₂, ?_⟩
  simp only [_root_.mul_inv_rev, map_mul]
  group

/-- Setoid on $G$ induced by $\theta$-twisted conjugacy. -/
def twistedConjSetoid : Setoid G where
  r := IsTwistedConjugate θ
  iseqv := ⟨IsTwistedConjugate.refl θ, IsTwistedConjugate.symm θ, IsTwistedConjugate.trans θ⟩

/-- Unfolding of the relation of `AutomorphicForm.twistedConjSetoid`. -/
theorem twistedConjSetoid_def : (twistedConjSetoid θ).r = IsTwistedConjugate θ := by rfl

/-- Equivalence characterization for `AutomorphicForm.twistedConjSetoid`. -/
theorem twistedConjSetoid_r (x y : G) :
    (twistedConjSetoid θ).r x y ↔ IsTwistedConjugate θ x y := Iff.rfl

/-- Quotient type of $\theta$-twisted conjugacy classes in $G$. -/
abbrev TwistedConjClasses : Type u := Quotient (twistedConjSetoid θ)

/-- Quotient equality in `AutomorphicForm.TwistedConjClasses`. -/
theorem mk_twistedConjClasses_eq_iff (x y : G) :
    (Quotient.mk (twistedConjSetoid θ) x : TwistedConjClasses θ) =
      Quotient.mk (twistedConjSetoid θ) y ↔ IsTwistedConjugate θ x y :=
  Quotient.eq

/-- The $\theta$-twisted centralizer
$G_{\gamma,\theta} = \{t \in G \mid t^{-1}\gamma\theta(t) = \gamma\}$. -/
def twistedCentralizer (γ : G) : Subgroup G where
  carrier := {t : G | t⁻¹ * γ * θ t = γ}
  one_mem' := by simp
  mul_mem' {t₁ t₂} ht₁ ht₂ := by
    change (t₁ * t₂)⁻¹ * γ * θ (t₁ * t₂) = γ
    rw [_root_.mul_inv_rev, map_mul]
    calc
      t₂⁻¹ * t₁⁻¹ * γ * (θ t₁ * θ t₂) = t₂⁻¹ * (t₁⁻¹ * γ * θ t₁) * θ t₂ := by group
      _ = t₂⁻¹ * γ * θ t₂ := by rw [ht₁]
      _ = γ := ht₂
  inv_mem' {t} ht := by
    change (t⁻¹)⁻¹ * γ * θ (t⁻¹) = γ
    rw [inv_inv, map_inv]
    calc
      t * γ * (θ t)⁻¹ = t * (t⁻¹ * γ * θ t) * (θ t)⁻¹ := by rw [ht]
      _ = γ := by group

/-- Unfolding of the carrier of `AutomorphicForm.twistedCentralizer`. -/
theorem twistedCentralizer_def (γ : G) :
    (twistedCentralizer θ γ : Set G) = {t : G | t⁻¹ * γ * θ t = γ} := by rfl

/-- Membership characterization for `AutomorphicForm.twistedCentralizer`. -/
@[simp, grind =]
theorem mem_twistedCentralizer_iff {γ t : G} :
    t ∈ twistedCentralizer θ γ ↔ t⁻¹ * γ * θ t = γ := Iff.rfl

/-- Commutation characterization $t \gamma = \gamma \theta(t)$ for `twistedCentralizer`. -/
theorem mem_twistedCentralizer_iff_mul {γ t : G} :
    t ∈ twistedCentralizer θ γ ↔ γ * θ t = t * γ := by
  rw [mem_twistedCentralizer_iff]
  constructor
  · intro h
    calc
      γ * θ t = t * (t⁻¹ * γ * θ t) := by group
      _ = t * γ := by rw [h]
  · intro h
    calc
      t⁻¹ * γ * θ t = t⁻¹ * (γ * θ t) := by group
      _ = t⁻¹ * (t * γ) := by rw [h]
      _ = γ := by group

/-- At the identity $\gamma = 1$, `twistedCentralizer θ 1` equals the fixed-point subgroup
$G^\theta$. -/
theorem mem_twistedCentralizer_one_iff {t : G} :
    t ∈ twistedCentralizer θ 1 ↔ θ t = t := by
  rw [mem_twistedCentralizer_iff_mul, one_mul, mul_one]

/-- When $\theta = \mathrm{id}$, `twistedCentralizer` reduces to the ordinary centralizer. -/
theorem twistedCentralizer_refl_eq_centralizer (γ : G) :
    twistedCentralizer (MulEquiv.refl G) γ = Subgroup.centralizer {γ} := by
  ext t
  rw [mem_twistedCentralizer_iff_mul, Subgroup.mem_centralizer_iff]
  simp [eq_comm]

/-- Twisted conjugation orbit map $G_{\gamma,\theta} \backslash G \to G$ sending
$G_{\gamma,\theta} g$ to $g^{-1}\gamma\theta(g)$. -/
def twistedConjOrbEval (γ : G) :
    RightCosetQuotient (twistedCentralizer θ γ) → G :=
  Quotient.lift (fun g : G ↦ g⁻¹ * γ * θ g) fun a b hab ↦ by
    have hcomm := (mem_twistedCentralizer_iff_mul θ).mp (QuotientGroup.rightRel_apply.mp hab)
    calc
      a⁻¹ * γ * θ a = b⁻¹ * ((b * a⁻¹) * γ) * θ a := by group
      _ = b⁻¹ * (γ * θ (b * a⁻¹)) * θ a := by rw [← hcomm]
      _ = b⁻¹ * γ * θ b := by rw [map_mul, map_inv]; group

/-- Evaluation of `AutomorphicForm.twistedConjOrbEval` on a right-coset representative. -/
@[simp, grind =]
theorem twistedConjOrbEval_mk (γ g : G) :
    twistedConjOrbEval θ γ (Quotient.mk (QuotientGroup.rightRel (twistedCentralizer θ γ)) g) =
      g⁻¹ * γ * θ g := by rfl

/-- Every point in the image of `twistedConjOrbEval` is $\theta$-twisted conjugate to $\gamma$. -/
theorem isTwistedConjugate_twistedConjOrbEval (γ : G)
    (q : RightCosetQuotient (twistedCentralizer θ γ)) :
    IsTwistedConjugate θ γ (twistedConjOrbEval θ γ q) := by
  induction q using Quotient.inductionOn with
  | h g => exact ⟨g, rfl⟩

/-- Injectivity of `AutomorphicForm.twistedConjOrbEval`. -/
theorem twistedConjOrbEval_injective (γ : G) :
    Function.Injective (twistedConjOrbEval θ γ) := by
  intro q₁ q₂ hq
  induction q₁ using Quotient.inductionOn with
  | h g₁ =>
    induction q₂ using Quotient.inductionOn with
    | h g₂ =>
      apply Quotient.sound
      change (QuotientGroup.rightRel (twistedCentralizer θ γ)).r g₁ g₂
      rw [QuotientGroup.rightRel_apply, mem_twistedCentralizer_iff]
      have hheq : g₁⁻¹ * γ * θ g₁ = g₂⁻¹ * γ * θ g₂ := hq
      have h1 : γ * θ g₁ = g₁ * (g₂⁻¹ * γ * θ g₂) := by rw [← hheq]; group
      rw [map_mul, map_inv]
      calc
        (g₂ * g₁⁻¹)⁻¹ * γ * (θ g₂ * (θ g₁)⁻¹) = g₁ * g₂⁻¹ * γ * θ g₂ * (θ g₁)⁻¹ := by group
        _ = (g₁ * (g₂⁻¹ * γ * θ g₂)) * (θ g₁)⁻¹ := by group
        _ = (γ * θ g₁) * (θ g₁)⁻¹ := by rw [h1]
        _ = γ := by group

/-- Canonical bijection $G_{\gamma,\theta} \backslash G \simeq \{\delta \in G \mid
\gamma \sim_\theta \delta\}$. -/
def twistedOrbitEquiv (γ : G) :
    RightCosetQuotient (twistedCentralizer θ γ) ≃ {y : G // IsTwistedConjugate θ γ y} where
  toFun q := ⟨twistedConjOrbEval θ γ q, isTwistedConjugate_twistedConjOrbEval θ γ q⟩
  invFun y := Quotient.mk _ y.2.choose
  left_inv q := by
    apply twistedConjOrbEval_injective θ γ
    exact (isTwistedConjugate_twistedConjOrbEval θ γ q).choose_spec
  right_inv y := by
    ext
    exact y.2.choose_spec

/-- Evaluation of `AutomorphicForm.twistedOrbitEquiv` on a coset representative. -/
@[simp]
theorem coe_twistedOrbitEquiv_mk (γ g : G) :
    ((twistedOrbitEquiv θ γ (Quotient.mk _ g) : {y : G // IsTwistedConjugate θ γ y}) : G) =
      g⁻¹ * γ * θ g := by rfl

/-- Cyclic twisted norm power $N_k(x) = x \theta(x) \cdots \theta^{k-1}(x)$. -/
def twistedNormPow : ℕ → G → G
  | 0, _ => 1
  | k + 1, x => x * θ (twistedNormPow k x)

/-- Base case $N_0(x) = 1$ for `AutomorphicForm.twistedNormPow`. -/
@[simp, grind =]
theorem twistedNormPow_zero (x : G) : twistedNormPow θ 0 x = 1 := by rfl

/-- Recursive identity $N_{k+1}(x) = x \cdot \theta(N_k(x))$ for `twistedNormPow`. -/
@[simp, grind =]
theorem twistedNormPow_succ (k : ℕ) (x : G) :
    twistedNormPow θ (k + 1) x = x * θ (twistedNormPow θ k x) := by rfl

/-- Evaluation $N_1(x) = x$. -/
theorem twistedNormPow_one (x : G) : twistedNormPow θ 1 x = x := by simp

/-- Evaluation $N_2(x) = x \cdot \theta(x)$. -/
theorem twistedNormPow_two (x : G) : twistedNormPow θ 2 x = x * θ x := by simp

/-- Right-peeling identity $N_{k+1}(x) = N_k(x) \cdot \theta^k(x)$. -/
theorem twistedNormPow_succ_right (k : ℕ) (x : G) :
    twistedNormPow θ (k + 1) x = twistedNormPow θ k x * θ^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      twistedNormPow θ (k + 2) x = x * θ (twistedNormPow θ (k + 1) x) := by rfl
      _ = x * θ (twistedNormPow θ k x * θ^[k] x) := by rw [ih]
      _ = (x * θ (twistedNormPow θ k x)) * θ (θ^[k] x) := by rw [map_mul, mul_assoc]
      _ = twistedNormPow θ (k + 1) x * θ^[k + 1] x := by
        rw [← twistedNormPow_succ, Function.iterate_succ_apply']

/-- Commutativity of $\theta$ with `twistedNormPow`: $N_k(\theta(x)) = \theta(N_k(x))$. -/
theorem twistedNormPow_map (k : ℕ) (x : G) :
    twistedNormPow θ k (θ x) = θ (twistedNormPow θ k x) := by
  induction k with
  | zero => simp
  | succ k ih => simp [twistedNormPow_succ, ih, map_mul]

/-- General Shintani–Kottwitz cocycle identity
$N_k(g^{-1} x \theta(g)) = g^{-1} N_k(x) \theta^k(g)$. -/
theorem twistedNormPow_twistedConj (k : ℕ) (g x : G) :
    twistedNormPow θ k (g⁻¹ * x * θ g) = g⁻¹ * twistedNormPow θ k x * θ^[k] g := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [twistedNormPow_succ, ih, map_mul, map_mul, map_inv, twistedNormPow_succ,
      Function.iterate_succ_apply']
    group

/-- When $\theta^r = \mathrm{id}$, $\theta$-twisted conjugacy maps $N_r$ to ordinary conjugacy:
$N_r(g^{-1} x \theta(g)) = g^{-1} N_r(x) g$. -/
theorem twistedNormPow_twistedConj_of_iterate_eq_id {r : ℕ}
    (hr : θ^[r] = id) (g x : G) :
    twistedNormPow θ r (g⁻¹ * x * θ g) = g⁻¹ * twistedNormPow θ r x * g := by
  rw [twistedNormPow_twistedConj, hr, id_eq]

/-- When $\theta^r = \mathrm{id}$, any $\theta$-twisted centralizer element centralizes
$N_r(\gamma)$. -/
theorem twistedCentralizer_le_centralizer_twistedNormPow {r : ℕ}
    (hr : θ^[r] = id) (γ : G) :
    twistedCentralizer θ γ ≤ Subgroup.centralizer {twistedNormPow θ r γ} := by
  intro t ht
  rw [Subgroup.mem_centralizer_iff]
  rintro _ rfl
  have ht' : t⁻¹ * γ * θ t = γ := ht
  have hnorm := twistedNormPow_twistedConj_of_iterate_eq_id θ hr t γ
  rw [ht'] at hnorm
  calc
    twistedNormPow θ r γ * t = t * (t⁻¹ * twistedNormPow θ r γ * t) := by group
    _ = t * twistedNormPow θ r γ := by rw [← hnorm]

/-- When $\theta^r = \mathrm{id}$, $N_r(\theta(x)) = x^{-1} N_r(x) x$. -/
theorem twistedNormPow_apply_eq_conj_of_iterate_eq_id {r : ℕ}
    (hr : θ^[r] = id) (x : G) :
    twistedNormPow θ r (θ x) = x⁻¹ * twistedNormPow θ r x * x := by
  have h1 : x * θ (twistedNormPow θ r x) = twistedNormPow θ r x * θ^[r] x := by
    simpa [twistedNormPow_succ] using twistedNormPow_succ_right θ r x
  rw [hr, id_eq] at h1
  rw [twistedNormPow_map]
  calc
    θ (twistedNormPow θ r x) = x⁻¹ * (x * θ (twistedNormPow θ r x)) := by group
    _ = x⁻¹ * (twistedNormPow θ r x * x) := by rw [h1]
    _ = x⁻¹ * twistedNormPow θ r x * x := by group

end TwistedConjugacy

/-! ### 2. Topological Twisted Centralizers, Non-Commutative Compact Fundamental Domains,
and Quotient Bridges -/

section TopologicalTwisted
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a Hausdorff topological group, the $\theta$-twisted centralizer of any $\gamma$ is closed
for $\theta \in \mathrm{Aut}_{\mathrm{cont}}(G)$. -/
theorem isClosed_twistedCentralizer [T2Space G] (θ : TauCeti.ContinuousAut G) (γ : G) :
    IsClosed (twistedCentralizer (θ : G ≃* G) γ : Set G) := by
  have hEq : (twistedCentralizer (θ : G ≃* G) γ : Set G) =
      (fun t : G ↦ (γ * θ t, t * γ)) ⁻¹' {p : G × G | p.1 = p.2} := by
    ext t
    simp only [SetLike.mem_coe, Set.mem_ofPred_eq, Set.mem_preimage,
      mem_twistedCentralizer_iff_mul]
    exact Iff.rfl
  rw [hEq]
  exact isClosed_diagonal.preimage
    ((continuous_const.mul θ.continuous).prodMk (continuous_id.mul continuous_const))

/-- Continuity of the twisted conjugation orbit evaluation map
$G_{\gamma,\theta} \backslash G \to G$. -/
theorem continuous_twistedConjOrbEval (θ : TauCeti.ContinuousAut G) (γ : G) :
    Continuous (twistedConjOrbEval (θ : G ≃* G) γ) :=
  ((continuous_inv.mul continuous_const).mul θ.continuous).quotient_lift _

/-- Canonical homeomorphism bridging `AutomorphicForm.RightCosetQuotient Γ`
(`QuotientGroup.rightRel`) and `MeasureTheory.RightCosetQuotient Γ` (`MulAction.orbitRel`). -/
def rightCosetQuotientEquiv (Γ : Subgroup G) :
    AutomorphicForm.RightCosetQuotient Γ ≃ₜ MeasureTheory.RightCosetQuotient Γ where
  toFun := Quotient.map' id fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    refine ⟨⟨b * a⁻¹, hab⟩⁻¹, ?_⟩
    simp [Subgroup.smul_def, mul_assoc]
  invFun := Quotient.map' id fun a b hab ↦ by
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
    obtain ⟨γ, hγ⟩ := hab
    rw [QuotientGroup.rightRel_apply]
    have hb : (γ : G) * b = a := hγ
    have heq : b * a⁻¹ = ((γ⁻¹ : Γ) : G) := by rw [← hb]; simp
    simp [heq]
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl
  continuous_toFun := continuous_quotient_mk'.quotient_lift _
  continuous_invFun := continuous_quotient_mk'.quotient_lift _

omit [IsTopologicalGroup G] in
/-- Unfolding of `AutomorphicForm.rightCosetQuotientEquiv` on a coset representative. -/
@[simp]
theorem rightCosetQuotientEquiv_mk (Γ : Subgroup G) (x : G) :
    rightCosetQuotientEquiv Γ (Quotient.mk (QuotientGroup.rightRel Γ) x) =
      MeasureTheory.rightCosetMk Γ x := by
  rw [MeasureTheory.rightCosetMk_def]
  rfl

omit [IsTopologicalGroup G] in
/-- Inverse evaluation of `AutomorphicForm.rightCosetQuotientEquiv` on a coset representative. -/
@[simp]
theorem rightCosetQuotientEquiv_symm_mk (Γ : Subgroup G) (x : G) :
    (rightCosetQuotientEquiv Γ).symm (MeasureTheory.rightCosetMk Γ x) =
      Quotient.mk (QuotientGroup.rightRel Γ) x := by
  rw [MeasureTheory.rightCosetMk_def]
  rfl

private def invQuotientHomeomorph (Γ : Subgroup G) : RightCosetQuotient Γ ≃ₜ G ⧸ Γ where
  toFun := Quotient.map' (fun g : G ↦ g⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.rightRel_apply] at hab; rw [QuotientGroup.leftRel_apply]
    simpa [inv_inv] using inv_mem hab
  invFun := Quotient.map' (fun g : G ↦ g⁻¹) fun a b hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab; rw [QuotientGroup.rightRel_apply]
    simpa [inv_inv] using inv_mem hab
  left_inv z := Quotient.inductionOn z fun g ↦ congrArg (Quotient.mk _) (inv_inv g)
  right_inv z := Quotient.inductionOn z fun g ↦ congrArg (Quotient.mk _) (inv_inv g)
  continuous_toFun := (continuous_quotient_mk'.comp continuous_inv).quotient_lift _
  continuous_invFun := (continuous_quotient_mk'.comp continuous_inv).quotient_lift _

private lemma invQuotientHomeomorph_symm_mk (Γ : Subgroup G) (g : G) :
    (invQuotientHomeomorph Γ).symm (QuotientGroup.mk g) = Quotient.mk _ g⁻¹ := rfl

/-- Any discrete subgroup $\Gamma$ with compact quotient $G / \Gamma$ in a locally compact
Hausdorff topological group $G$ (not necessarily commutative) admits a relatively compact Borel
strict fundamental domain for left multiplication by $\Gamma$. -/
theorem exists_strict_compact_fundamentalDomain_noncomm
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)] :
    ∃ E : Set G, MeasurableSet E ∧ IsCompact (closure E) ∧
      ∀ x : G, ∃! γ : Γ, (γ : G) * x ∈ E := by
  classical
  have h1_open : IsOpen ({(1 : Γ)} : Set Γ) := isOpen_discrete _
  rw [isOpen_induced_iff] at h1_open
  obtain ⟨W, hW_open, hW_eq⟩ := h1_open
  have h1W : (1 : G) ∈ W := by
    have hmem : (1 : Γ) ∈ ((↑) : Γ → G) ⁻¹' W := by rw [hW_eq]; exact Set.mem_singleton 1
    exact hmem
  have hW_inter : ∀ γ : Γ, (γ : G) ∈ W → γ = 1 := by
    intro γ hγ
    have hmem : γ ∈ ((↑) : Γ → G) ⁻¹' W := hγ
    rw [hW_eq] at hmem
    exact Set.mem_singleton_iff.mp hmem
  have hdiv_cont : Continuous (fun p : G × G ↦ p.1 * p.2⁻¹) :=
    continuous_fst.mul continuous_snd.inv
  have hpre_nhds : (fun p : G × G ↦ p.1 * p.2⁻¹) ⁻¹' W ∈ 𝓝 ((1 : G), (1 : G)) :=
    (hW_open.preimage hdiv_cont).mem_nhds (by simpa using h1W)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre_nhds
  obtain ⟨S₁, hS₁, S₂, hS₂, hS₁₂⟩ := hpre_nhds
  obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let V : Set G := interior S₁ ∩ interior S₂ ∩ interior K
  have hV_open : IsOpen V := (isOpen_interior.inter isOpen_interior).inter isOpen_interior
  have h1V : (1 : G) ∈ V :=
    ⟨⟨mem_interior_iff_mem_nhds.mpr hS₁, mem_interior_iff_mem_nhds.mpr hS₂⟩,
      mem_interior_iff_mem_nhds.mpr hK_nhds⟩
  have hV_comp : IsCompact (closure V) :=
    hK_comp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.inter_subset_right.trans interior_subset) hK_comp.isClosed)
  have hV_disj : ∀ a ∈ V, ∀ b ∈ V, ∀ γ : Γ, a * b⁻¹ = (γ : G) → γ = 1 := by
    intro a ha b hb γ hγ
    have hab : a * b⁻¹ ∈ W :=
      hS₁₂ (Set.mk_mem_prod (interior_subset ha.1.1) (interior_subset hb.1.2))
    exact hW_inter γ (hγ ▸ hab)
  let eQ := (invQuotientHomeomorph Γ).symm
  have hCompactRQ : CompactSpace (AutomorphicForm.RightCosetQuotient Γ) := eQ.compactSpace
  let q : G → AutomorphicForm.RightCosetQuotient Γ := Quotient.mk (QuotientGroup.rightRel Γ)
  have hq_eq : q = fun g : G ↦ eQ (QuotientGroup.mk g⁻¹) := by
    funext g
    simp [q, eQ, invQuotientHomeomorph_symm_mk]
  have hq_open : IsOpenMap q := by
    rw [hq_eq]
    exact eQ.isOpenMap.comp (QuotientGroup.isOpenMap_coe.comp (Homeomorph.inv G).isOpenMap)
  have hcover : (Set.univ : Set (AutomorphicForm.RightCosetQuotient Γ)) ⊆
      ⋃ g : G, q '' ((· * g) '' V) := by
    intro c _
    obtain ⟨g, rfl⟩ := Quotient.mk_surjective c
    exact Set.mem_iUnion.mpr ⟨g, g, ⟨1, h1V, one_mul g⟩, rfl⟩
  obtain ⟨s, hs_cover⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ q '' ((· * g) '' V))
    (fun g ↦ hq_open _ ((Homeomorph.mulRight g).isOpenMap _ hV_open)) hcover
  let n : ℕ := Fintype.card s
  let e : Fin n ≃ s := (Fintype.equivFin s).symm
  let U : Fin n → Set G := fun i ↦ (· * (e i : G)) '' V
  have hU_open : ∀ i, IsOpen (U i) := fun i ↦ (Homeomorph.mulRight (e i : G)).isOpenMap _ hV_open
  have hU_comp : ∀ i, IsCompact (closure (U i)) := by
    intro i
    change IsCompact (closure ((Homeomorph.mulRight (e i : G)) '' V))
    rw [((Homeomorph.mulRight (e i : G)).image_closure V).symm]
    exact hV_comp.image (Homeomorph.mulRight (e i : G)).continuous
  have hU_disj : ∀ i, ∀ a ∈ U i, ∀ b ∈ U i, ∀ γ : Γ, (γ : G) * a = b → γ = 1 := by
    intro i a ⟨v₁, hv₁, ha⟩ b ⟨v₂, hv₂, hb⟩ γ hγ
    dsimp only at ha hb
    apply hV_disj v₂ hv₂ v₁ hv₁ γ
    have hmul : (γ : G) * v₁ * (e i : G) = v₂ * (e i : G) := by rw [mul_assoc, ha, hb, hγ]
    have hv : (γ : G) * v₁ = v₂ := mul_right_cancel hmul
    rw [← hv, mul_inv_cancel_right]
  have hU_cover : ∀ x : G, ∃ i : Fin n, ∃ γ : Γ, (γ : G) * x ∈ U i := by
    intro x
    have hx : q x ∈ ⋃ g ∈ s, q '' ((· * g) '' V) := hs_cover (Set.mem_univ (q x))
    rw [Set.mem_iUnion₂] at hx
    obtain ⟨g, hg, y, hy, hyx⟩ := hx
    have hquot : q y = q x := hyx
    have hrel : (QuotientGroup.rightRel Γ).r y x := Quotient.exact hquot
    rw [QuotientGroup.rightRel_apply] at hrel
    have hγmem : y * x⁻¹ ∈ Γ := by simpa using Γ.inv_mem hrel
    refine ⟨e.symm ⟨g, hg⟩, ⟨y * x⁻¹, hγmem⟩, ?_⟩
    simpa [U, mul_assoc] using hy
  let sat : Fin n → Set G := fun j ↦ ⋃ γ : Γ, ((γ : G) * ·) '' U j
  have hsat_open : ∀ j, IsOpen (sat j) := fun j ↦
    isOpen_iUnion fun γ ↦ (Homeomorph.mulLeft (γ : G)).isOpenMap _ (hU_open j)
  let piece : Fin n → Set G := fun i ↦ U i \ ⋃ (j : Fin n) (_ : j < i), sat j
  have hpiece_meas : ∀ i, MeasurableSet (piece i) := fun i ↦
    (hU_open i).measurableSet.diff
      (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hsat_open j).measurableSet
  let E : Set G := ⋃ i : Fin n, piece i
  refine ⟨E, MeasurableSet.iUnion hpiece_meas, ?_, ?_⟩
  · have hsub : E ⊆ ⋃ i : Fin n, closure (U i) := by
      intro x hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, subset_closure hi.1⟩
    have hcomp : IsCompact (⋃ i : Fin n, closure (U i)) := isCompact_iUnion hU_comp
    exact hcomp.of_isClosed_subset isClosed_closure (closure_minimal hsub hcomp.isClosed)
  · intro x
    let P : ℕ → Prop := fun k ↦ ∃ hk : k < n, ∃ γ : Γ, (γ : G) * x ∈ U ⟨k, hk⟩
    have hP_ex : ∃ k, P k := by
      obtain ⟨i, γ, hγ⟩ := hU_cover x
      exact ⟨i.1, i.2, γ, hγ⟩
    let k₀ := Nat.find hP_ex
    obtain ⟨hk₀_lt, γ₀, hγ₀⟩ := Nat.find_spec hP_ex
    let i₀ : Fin n := ⟨k₀, hk₀_lt⟩
    have hmem : (γ₀ : G) * x ∈ E := by
      refine Set.mem_iUnion.mpr ⟨i₀, hγ₀, ?_⟩
      intro hbad
      rw [Set.mem_iUnion₂] at hbad
      obtain ⟨j, hj_lt, hjsat⟩ := hbad
      rw [Set.mem_iUnion] at hjsat
      obtain ⟨δ, y, hy, hδy⟩ := hjsat
      refine Nat.find_min hP_ex hj_lt ⟨j.2, δ⁻¹ * γ₀, ?_⟩
      have heq : ((δ⁻¹ * γ₀ : Γ) : G) * x = y := by
        rw [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, ← hδy, inv_mul_cancel_left]
      rwa [heq]
    refine ⟨γ₀, hmem, ?_⟩
    intro γ hγ
    obtain ⟨i, hiU, hi_not⟩ := Set.mem_iUnion.mp hγ
    have hi_eq : i = i₀ := by
      rcases lt_trichotomy i i₀ with hlt | rfl | hgt
      · exact False.elim (Nat.find_min hP_ex hlt ⟨i.2, γ, hiU⟩)
      · rfl
      · exact False.elim <| hi_not <|
          Set.mem_iUnion₂.mpr ⟨i₀, hgt, Set.mem_iUnion.mpr ⟨γ * γ₀⁻¹, (γ₀ : G) * x, hγ₀, by
            simp [mul_assoc]⟩⟩
    subst hi_eq
    exact mul_inv_eq_one.mp <|
      hU_disj i₀ _ hγ₀ _ hiU (γ * γ₀⁻¹) (by simp [mul_assoc])

end TopologicalTwisted

/-! ### 3. Twisted Automorphic Kernels, Compact Support Finiteness, and Joint Continuity -/

section TwistedAutomorphicKernel
variable {G : Type*} [Group G] (Γ : Subgroup G) (θ : G ≃* G)

/-- Individual summand $f(x^{-1} \gamma \theta(y))$ in the twisted automorphic kernel. -/
def twistedKernelSummand (f : G → ℂ) (x y : G) (γ : Γ) : ℂ :=
  f (x⁻¹ * (γ : G) * θ y)

/-- Pointwise formula for `AutomorphicForm.twistedKernelSummand`. -/
@[simp, grind =]
theorem twistedKernelSummand_apply (f : G → ℂ) (x y : G) (γ : Γ) :
    twistedKernelSummand Γ θ f x y γ = f (x⁻¹ * (γ : G) * θ y) := by rfl

/-- The **$\theta$-twisted automorphic kernel**
$K_{f,\theta}(x, y) = \sum_{\gamma \in \Gamma} f(x^{-1} \gamma \theta(y))$. -/
def twistedAutomorphicKernel (f : G → ℂ) (x y : G) : ℂ :=
  ∑' γ : Γ, f (x⁻¹ * (γ : G) * θ y)

/-- Unfolding formula for `AutomorphicForm.twistedAutomorphicKernel`. -/
theorem twistedAutomorphicKernel_def (f : G → ℂ) (x y : G) :
    twistedAutomorphicKernel Γ θ f x y = ∑' γ : Γ, f (x⁻¹ * (γ : G) * θ y) := by rfl

/-- Diagonal restriction
$K_{f,\theta}(x, x) = \sum_{\gamma \in \Gamma} f(x^{-1}\gamma\theta(x))$
of the twisted automorphic kernel. -/
def twistedAutomorphicKernelDiag (f : G → ℂ) (x : G) : ℂ :=
  twistedAutomorphicKernel Γ θ f x x

/-- Unfolding formula for `AutomorphicForm.twistedAutomorphicKernelDiag`. -/
@[simp]
theorem twistedAutomorphicKernelDiag_def (f : G → ℂ) (x : G) :
    twistedAutomorphicKernelDiag Γ θ f x = twistedAutomorphicKernel Γ θ f x x := by rfl

/-- Untwisted automorphic kernel $K_f(x, y) = \sum_{\gamma \in \Gamma} f(x^{-1} \gamma y)$ as
the special case $\theta = \mathrm{id}$. -/
def automorphicKernel (f : G → ℂ) (x y : G) : ℂ :=
  twistedAutomorphicKernel Γ (MulEquiv.refl G) f x y

/-- Unfolding formula for `AutomorphicForm.automorphicKernel`. -/
theorem automorphicKernel_def (f : G → ℂ) (x y : G) :
    automorphicKernel Γ f x y = ∑' γ : Γ, f (x⁻¹ * (γ : G) * y) := by rfl

/-- Vanishing of the twisted automorphic kernel at $f = 0$. -/
@[simp]
theorem twistedAutomorphicKernel_zero (x y : G) :
    twistedAutomorphicKernel Γ θ 0 x y = 0 := by
  simp [twistedAutomorphicKernel_def]

/-- Left $\Gamma$-invariance $K_{f,\theta}(\gamma_0 x, y) = K_{f,\theta}(x, y)$ unconditionally in
the first variable. -/
theorem twistedAutomorphicKernel_mul_left (f : G → ℂ) (γ₀ : Γ) (x y : G) :
    twistedAutomorphicKernel Γ θ f ((γ₀ : G) * x) y = twistedAutomorphicKernel Γ θ f x y := by
  simp only [twistedAutomorphicKernel_def]
  let e : Γ ≃ Γ := Equiv.mulLeft γ₀⁻¹
  rw [← e.tsum_eq (fun γ : Γ ↦ f (x⁻¹ * (γ : G) * θ y))]
  refine tsum_congr fun γ ↦ ?_
  simp only [e, Equiv.coe_mulLeft, Subgroup.coe_mul, Subgroup.coe_inv]
  congr 1
  group

/-- Right $\Gamma$-invariance $K_{f,\theta}(x, \gamma_0 y) = K_{f,\theta}(x, y)$ when $\theta$
stabilizes $\Gamma$ ($\theta(\Gamma) = \Gamma$). -/
theorem twistedAutomorphicKernel_mul_right
    (hΓ : Γ.map (θ : G →* G) = Γ) (f : G → ℂ) (γ₀ : Γ) (x y : G) :
    twistedAutomorphicKernel Γ θ f x ((γ₀ : G) * y) = twistedAutomorphicKernel Γ θ f x y := by
  simp only [twistedAutomorphicKernel_def]
  have hθγ₀ : θ (γ₀ : G) ∈ Γ := by
    have hmem : θ (γ₀ : G) ∈ Γ.map (θ : G →* G) := ⟨γ₀, γ₀.2, rfl⟩
    rwa [hΓ] at hmem
  let γ₁ : Γ := ⟨θ (γ₀ : G), hθγ₀⟩
  let e : Γ ≃ Γ := Equiv.mulRight γ₁
  rw [← e.tsum_eq (fun γ : Γ ↦ f (x⁻¹ * (γ : G) * θ y))]
  refine tsum_congr fun γ ↦ ?_
  simp only [e, Equiv.coe_mulRight, Subgroup.coe_mul, γ₁, map_mul]
  congr 1
  group

/-- Diagonal left $\Gamma$-invariance $K_{f,\theta}(\gamma_0 x, \gamma_0 x) = K_{f,\theta}(x, x)$
when $\theta(\Gamma) = \Gamma$. -/
theorem twistedAutomorphicKernelDiag_mul_left
    (hΓ : Γ.map (θ : G →* G) = Γ) (f : G → ℂ) (γ₀ : Γ) (x : G) :
    twistedAutomorphicKernelDiag Γ θ f ((γ₀ : G) * x) =
      twistedAutomorphicKernelDiag Γ θ f x := by
  rw [twistedAutomorphicKernelDiag_def, twistedAutomorphicKernel_mul_left,
    twistedAutomorphicKernel_mul_right Γ θ hΓ, twistedAutomorphicKernelDiag_def]

/-- `IsLeftSubgroupInvariant` witness for `twistedAutomorphicKernelDiag` under
$\theta(\Gamma) = \Gamma$. -/
theorem isLeftSubgroupInvariant_twistedAutomorphicKernelDiag
    (hΓ : Γ.map (θ : G →* G) = Γ) (f : G → ℂ) :
    IsLeftSubgroupInvariant Γ (twistedAutomorphicKernelDiag Γ θ f) := by
  rw [isLeftSubgroupInvariant_iff]
  rintro γ₀ hγ₀ x
  exact twistedAutomorphicKernelDiag_mul_left Γ θ hΓ f ⟨γ₀, hγ₀⟩ x

/-- Scalar homogeneity $K_{c f, \theta}(x, y) = c \, K_{f,\theta}(x, y)$. -/
theorem twistedAutomorphicKernel_smul (c : ℂ) (f : G → ℂ) (x y : G) :
    twistedAutomorphicKernel Γ θ (c • f) x y = c * twistedAutomorphicKernel Γ θ f x y := by
  simp only [twistedAutomorphicKernel_def, Pi.smul_apply, smul_eq_mul, tsum_mul_left]

/-- Additivity $K_{f_1 + f_2, \theta}(x, y) = K_{f_1,\theta}(x, y) + K_{f_2,\theta}(x, y)$ when
both series are summable. -/
theorem twistedAutomorphicKernel_add {f₁ f₂ : G → ℂ} {x y : G}
    (h₁ : Summable fun γ : Γ ↦ f₁ (x⁻¹ * (γ : G) * θ y))
    (h₂ : Summable fun γ : Γ ↦ f₂ (x⁻¹ * (γ : G) * θ y)) :
    twistedAutomorphicKernel Γ θ (f₁ + f₂) x y =
      twistedAutomorphicKernel Γ θ f₁ x y + twistedAutomorphicKernel Γ θ f₂ x y := by
  simpa [twistedAutomorphicKernel_def] using h₁.tsum_add h₂

/-- Support finiteness on compact sets: if $K_1, K_2, C \subseteq G$ are compact and $\Gamma \le G$
is discrete in a $T_1$ topological group, only finitely many $\gamma \in \Gamma$ satisfy
$x^{-1}\gamma\theta(y) \in C$ for some $(x, y) \in K_1 \times K_2$. -/
theorem finite_twistedKernelSupport_compact
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [DiscreteTopology Γ]
    (θc : TauCeti.ContinuousAut G) {K₁ K₂ C : Set G}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) (hC : IsCompact C) :
    {γ : Γ | ∃ x ∈ K₁, ∃ y ∈ K₂, x⁻¹ * (γ : G) * θc y ∈ C}.Finite := by
  let M : Set G := K₁ * C * (θc '' K₂)⁻¹
  have hM : IsCompact M := (hK₁.mul hC).mul (hK₂.image θc.continuous).inv
  have hclosed : IsClosed (Γ : Set G) := Subgroup.isClosed_of_discreteTopology
  have hfin : (Subtype.val ⁻¹' M : Set Γ).Finite :=
    (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hM).finite_of_discrete
  refine hfin.subset ?_
  rintro γ ⟨x, hx, y, hy, hxy⟩
  refine Set.mem_preimage.mpr (Set.mem_mul.mpr ⟨x * (x⁻¹ * (γ : G) * θc y),
    Set.mem_mul.mpr ⟨x, hx, x⁻¹ * (γ : G) * θc y, hxy, rfl⟩,
    (θc y)⁻¹, Set.mem_inv.mpr (by simp only [inv_inv]; exact ⟨y, hy, rfl⟩), by group⟩)

/-- On compact sets $K_1 \times K_2$, any compactly supported function $f$ reduces
`twistedAutomorphicKernel` to a uniform finite sum over a `Finset Γ`. -/
theorem twistedAutomorphicKernel_eq_sum_finset_of_compact
    [TopologicalSpace G] [IsTopologicalGroup G] [T1Space G] [DiscreteTopology Γ]
    (θc : TauCeti.ContinuousAut G) {f : G → ℂ} (hf : HasCompactSupport f)
    {K₁ K₂ : Set G} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ S : Finset Γ, ∀ x ∈ K₁, ∀ y ∈ K₂,
      twistedAutomorphicKernel Γ (θc : G ≃* G) f x y =
        ∑ γ ∈ S, f (x⁻¹ * (γ : G) * θc y) := by
  have hfin := finite_twistedKernelSupport_compact Γ θc hK₁ hK₂ hf.isCompact
  refine ⟨hfin.toFinset, fun x hx y hy ↦ ?_⟩
  rw [twistedAutomorphicKernel_def]
  refine tsum_eq_sum fun γ hγS ↦ ?_
  by_contra hne
  apply hγS
  rw [Set.Finite.mem_toFinset]
  exact ⟨x, hx, y, hy, subset_tsupport f (Function.mem_support.mpr hne)⟩

private lemma continuous_sum_finset {α ι : Type*} [TopologicalSpace α]
    (S : Finset ι) (F : ι → α → ℂ) (hF : ∀ i ∈ S, Continuous (F i)) :
    Continuous (fun a ↦ ∑ i ∈ S, F i a) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Joint continuity of $(x, y) \mapsto K_{f,\theta}(x, y)$ for $f \in C_c(G)$ when $G$ is
locally compact $T_1$ and $\Gamma$ is discrete. -/
theorem continuous_twistedAutomorphicKernel
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
    [DiscreteTopology Γ] (θc : TauCeti.ContinuousAut G) {f : G → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (fun p : G × G ↦ twistedAutomorphicKernel Γ (θc : G ≃* G) f p.1 p.2) := by
  classical
  rw [continuous_iff_continuousAt]
  rintro ⟨x₀, y₀⟩
  obtain ⟨K₁, hK₁_comp, hK₁_nhds⟩ := exists_compact_mem_nhds x₀
  obtain ⟨K₂, hK₂_comp, hK₂_nhds⟩ := exists_compact_mem_nhds y₀
  obtain ⟨S, hS⟩ := twistedAutomorphicKernel_eq_sum_finset_of_compact Γ θc hf_supp hK₁_comp hK₂_comp
  have hcontFin : Continuous (fun p : G × G ↦ ∑ γ ∈ S, f (p.1⁻¹ * (γ : G) * θc p.2)) :=
    continuous_sum_finset S (fun γ (p : G × G) ↦ f (p.1⁻¹ * (γ : G) * θc p.2)) fun γ _ ↦
      hf_cont.comp ((continuous_fst.inv.mul continuous_const).mul
        (θc.continuous.comp continuous_snd))
  refine hcontFin.continuousAt.congr ?_
  rw [nhds_prod_eq]
  filter_upwards [Filter.prod_mem_prod hK₁_nhds hK₂_nhds] with ⟨x, y⟩ ⟨hx, hy⟩
  exact (hS x hx y hy).symm

/-- Continuity of the diagonal kernel $x \mapsto K_{f,\theta}(x, x)$ for $f \in C_c(G)$. -/
theorem continuous_twistedAutomorphicKernelDiag
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
    [DiscreteTopology Γ] (θc : TauCeti.ContinuousAut G) {f : G → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f) :=
  (continuous_twistedAutomorphicKernel Γ θc hf_cont hf_supp).comp
    (continuous_id.prodMk continuous_id)

/-- Continuity of the descended kernel $x \mapsto K_{f,\theta}(x, x)$ on $\Gamma \backslash G$
when $\theta(\Gamma) = \Gamma$. -/
theorem continuous_leftCosetEval_twistedAutomorphicKernelDiag
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T1Space G]
    [DiscreteTopology Γ] (θc : TauCeti.ContinuousAut G)
    (hΓ : Γ.map ((θc : G ≃* G) : G →* G) = Γ) {f : G → ℂ}
    (hf_cont : Continuous f) (hf_supp : HasCompactSupport f) :
    Continuous (leftCosetEval Γ (twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f)) := by
  have hinv := isLeftSubgroupInvariant_twistedAutomorphicKernelDiag Γ (θc : G ≃* G) hΓ f
  have heq : leftCosetEval Γ (twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f) =
      Quotient.lift (twistedAutomorphicKernelDiag Γ (θc : G ≃* G) f) fun a b hab ↦ by
        change (QuotientGroup.rightRel Γ).r a b at hab
        rw [QuotientGroup.rightRel_apply] at hab
        simpa [inv_mul_cancel_right] using (hinv _ hab a).symm := by
    funext q
    induction q using Quotient.inductionOn with
    | h x => simp [leftCosetEval_mk hinv]
  rw [heq]
  exact (continuous_twistedAutomorphicKernelDiag Γ θc hf_cont hf_supp).quotient_lift _

end TwistedAutomorphicKernel

/-! ### 4. Quotient Measure Bridge and Twisted Right Convolution Kernel Unfolding -/

section TwistedKernelOperator
variable {G : Type*} [Group G]

/-- Twisted right convolution operator $(R_\theta(f)\varphi)(x) =
\int_G f(z)\,\varphi(\theta^{-1}(x z))\,\mathrm{d}\mu_G(z)$. -/
def twistedRightConv [MeasurableSpace G] (μG : MeasureTheory.Measure G)
    (θ : G ≃* G) (f φ : G → ℂ) (x : G) : ℂ :=
  ∫ z, f z * φ (θ.symm (x * z)) ∂μG

/-- Pointwise integral unfolding for `AutomorphicForm.twistedRightConv`. -/
@[simp]
theorem twistedRightConv_apply [MeasurableSpace G] (μG : MeasureTheory.Measure G)
    (θ : G ≃* G) (f φ : G → ℂ) (x : G) :
    twistedRightConv μG θ f φ x = ∫ z, f z * φ (θ.symm (x * z)) ∂μG := by rfl

/-- At $\theta = \mathrm{id}$, `twistedRightConv` reduces to ordinary right convolution. -/
theorem twistedRightConv_refl_apply [MeasurableSpace G] (μG : MeasureTheory.Measure G)
    (f φ : G → ℂ) (x : G) :
    twistedRightConv μG (MulEquiv.refl G) f φ x = ∫ z, f z * φ (x * z) ∂μG := by rfl

/-- **Quotient-to-Fundamental-Domain Integral Bridge**: integrating a $\Gamma$-left-invariant
continuous function $F : G \to E$ against `MeasureTheory.rightCosetMeasure Γ μG` equals
integrating $F$ over any measurable fundamental domain `E₀` for `Γ`. -/
theorem integral_rightCosetMeasure_eq_setIntegral_fundamentalDomain
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] (μG : MeasureTheory.Measure G)
    [MeasureTheory.SMulInvariantMeasure Γ G μG]
    {E₀ : Set G} (hE₀ : MeasureTheory.IsFundamentalDomain Γ E₀ μG)
    {F : G → E} (hF_meas : MeasureTheory.StronglyMeasurable F)
    (hF_inv : IsLeftSubgroupInvariant Γ F) :
    ∫ q : MeasureTheory.RightCosetQuotient Γ,
      F (MeasureTheory.borelRightCosetSection Γ q) ∂MeasureTheory.rightCosetMeasure Γ μG =
        ∫ x in E₀, F x ∂μG := by
  let s := MeasureTheory.borelFundamentalDomain Γ
  have hs_fd : MeasureTheory.IsFundamentalDomain Γ s μG :=
    MeasureTheory.isFundamentalDomain_borelFundamentalDomain Γ μG
  have hs_meas : MeasurableSet s := MeasureTheory.measurableSet_borelFundamentalDomain Γ
  have hmap : MeasureTheory.rightCosetMeasure Γ μG =
      (μG.restrict s).map (MeasureTheory.rightCosetMk Γ) :=
    MeasureTheory.rightCosetMeasure_def Γ μG
  have hcomp_meas : MeasureTheory.AEStronglyMeasurable
      (fun q : MeasureTheory.RightCosetQuotient Γ ↦
        F (MeasureTheory.borelRightCosetSection Γ q))
      ((μG.restrict s).map (MeasureTheory.rightCosetMk Γ)) :=
    (hF_meas.comp_measurable
      (MeasureTheory.measurable_borelRightCosetSection Γ)).aestronglyMeasurable
  rw [hmap, MeasureTheory.integral_map (MeasureTheory.measurable_rightCosetMk Γ).aemeasurable
    hcomp_meas]
  have hae : ∀ᵐ x ∂(μG.restrict s),
      F (MeasureTheory.borelRightCosetSection Γ (MeasureTheory.rightCosetMk Γ x)) = F x := by
    filter_upwards [MeasureTheory.ae_restrict_mem hs_meas] with x hx
    rw [MeasureTheory.borelRightCosetSection_eq_of_mem Γ hx]
  rw [MeasureTheory.integral_congr_ae hae]
  have h_countable : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  refine hs_fd.setIntegral_eq hE₀ fun γ x ↦ ?_
  exact hF_inv (γ : G) γ.2 x

/-- **Kernel Unfolding Identity for Twisted Right Convolution**:
under left Haar invariance of $\mu_G$, $\theta$-preservation of $\mu_G$, compact quotient
$G/\Gamma$, and $\theta(\Gamma) = \Gamma$, $(R_\theta(f)\varphi)(x)$ unfolds into integrating
$K_{f,\theta}(x, s(q))\,\varphi(s(q))$ over $\Gamma \backslash G$ with the Borel quotient measure
`MeasureTheory.rightCosetMeasure`. -/
theorem integral_twistedRightConv_eq_kernel_cocompact
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [DiscreteTopology Γ] [CompactSpace (G ⧸ Γ)]
    (μG : MeasureTheory.Measure G) [μG.IsHaarMeasure]
    (θc : TauCeti.ContinuousAut G)
    (hθmeas : MeasureTheory.Measure.map θc μG = μG)
    (hΓ : Γ.map ((θc : G ≃* G) : G →* G) = Γ)
    {f φ : G → ℂ} (hf_cont : Continuous f) (hf_supp : HasCompactSupport f)
    (hφ_cont : Continuous φ) (hφ_inv : IsLeftSubgroupInvariant Γ φ) (x : G) :
    twistedRightConv μG (θc : G ≃* G) f φ x =
      ∫ q : MeasureTheory.RightCosetQuotient Γ,
        twistedAutomorphicKernel Γ (θc : G ≃* G) f x
          (MeasureTheory.borelRightCosetSection Γ q) *
        leftCosetEval Γ φ ((rightCosetQuotientEquiv Γ).symm q)
        ∂MeasureTheory.rightCosetMeasure Γ μG := by
  let θ : G ≃* G := θc
  let hComb : G ≃ₜ G := (θc : G ≃ₜ G).trans (Homeomorph.mulLeft x⁻¹)
  let eComb : G ≃ᵐ G := hComb.toMeasurableEquiv
  have heComb_apply : ∀ y : G, eComb y = x⁻¹ * θ y := fun _ ↦ rfl
  have hθ_mp : MeasureTheory.MeasurePreserving θ μG μG := ⟨θc.continuous.measurable, hθmeas⟩
  have hcomb_mp : MeasureTheory.MeasurePreserving eComb μG μG := by
    change MeasureTheory.MeasurePreserving (fun y : G ↦ x⁻¹ * θ y) μG μG
    exact (MeasureTheory.measurePreserving_mul_left μG x⁻¹).comp hθ_mp
  have h_integrand_eq : ∀ y : G, f (x⁻¹ * θ y) * φ y =
      f (eComb y) * φ (θ.symm (x * eComb y)) := fun y ↦ by
    rw [heComb_apply]
    simp [θ]
  have h_int_sub : MeasureTheory.Integrable (fun y : G ↦ f (x⁻¹ * θ y) * φ y) μG := by
    have hcont : Continuous (fun y : G ↦ f (x⁻¹ * θ y) * φ y) :=
      (hf_cont.comp (continuous_const.mul θc.continuous)).mul hφ_cont
    have hsupp : HasCompactSupport (fun y : G ↦ f (x⁻¹ * θ y) * φ y) := by
      refine HasCompactSupport.mul_right ?_
      change HasCompactSupport (f ∘ hComb)
      exact hf_supp.comp_homeomorph hComb
    exact hcont.integrable_of_hasCompactSupport hsupp
  have hstep1 : twistedRightConv μG θ f φ x = ∫ y : G, f (x⁻¹ * θ y) * φ y ∂μG := by
    rw [twistedRightConv_apply, ← hcomb_mp.integral_comp' (fun z : G ↦ f z * φ (θ.symm (x * z)))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    exact (h_integrand_eq y).symm
  obtain ⟨E, hE_meas, hE_comp, hE_uniq⟩ := exists_strict_compact_fundamentalDomain_noncomm Γ
  have hE_fd : MeasureTheory.IsFundamentalDomain Γ E μG :=
    MeasureTheory.IsFundamentalDomain.mk' hE_meas.nullMeasurableSet fun g ↦ hE_uniq g
  have h_countable : Countable Γ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  rw [hstep1, hE_fd.integral_eq_tsum'' (fun y : G ↦ f (x⁻¹ * θ y) * φ y) h_int_sub]
  have hΓ_fwd : ∀ g ∈ Γ, θ g ∈ Γ := fun g hg ↦ by
    have hmem : θ g ∈ Γ.map (θ : G →* G) := ⟨g, hg, rfl⟩
    rwa [hΓ] at hmem
  have hΓ_symm : ∀ γ : Γ, θ.symm (γ : G) ∈ Γ := by
    intro γ
    have hmem : (γ : G) ∈ Γ.map (θ : G →* G) := by rw [hΓ]; exact γ.2
    obtain ⟨δ, hδ, hδγ⟩ := hmem
    have hEq : θ.symm (γ : G) = δ := by rw [← hδγ]; exact θ.symm_apply_apply δ
    rwa [hEq]
  let eΓ : Γ ≃ Γ :=
    { toFun := fun γ ↦ ⟨θ (γ : G), hΓ_fwd (γ : G) γ.2⟩
      invFun := fun γ ↦ ⟨θ.symm (γ : G), hΓ_symm γ⟩
      left_inv := fun γ ↦ Subtype.ext (θ.symm_apply_apply (γ : G))
      right_inv := fun γ ↦ Subtype.ext (θ.apply_symm_apply (γ : G)) }
  have h_reindex :
      (∑' γ : Γ, ∫ y in E, f (x⁻¹ * θ (γ • y)) * φ (γ • y) ∂μG) =
        ∑' γ : Γ, ∫ y in E, f (x⁻¹ * (γ : G) * θ y) * φ y ∂μG := by
    rw [← eΓ.tsum_eq fun γ ↦ ∫ y in E, f (x⁻¹ * (γ : G) * θ y) * φ y ∂μG]
    refine tsum_congr fun γ ↦ ?_
    refine MeasureTheory.setIntegral_congr_fun hE_meas fun y _ ↦ ?_
    have hsmul : (γ • y : G) = (γ : G) * y := rfl
    have hφy : φ ((γ : G) * y) = φ y :=
      (isLeftSubgroupInvariant_iff Γ φ).mp hφ_inv (γ : G) γ.2 y
    dsimp [eΓ]
    rw [hsmul, map_mul, hφy, mul_assoc]
  rw [h_reindex]
  have hfin := finite_twistedKernelSupport_compact Γ θc
    (isCompact_singleton (x := x)) hE_comp hf_supp.isCompact
  let S : Finset Γ := hfin.toFinset
  have hS : ∀ y ∈ closure E,
      twistedAutomorphicKernel Γ (θc : G ≃* G) f x y =
        ∑ γ ∈ S, f (x⁻¹ * (γ : G) * θc y) := by
    intro y hy
    rw [twistedAutomorphicKernel_def]
    refine tsum_eq_sum fun γ hγS ↦ ?_
    by_contra hne
    apply hγS
    rw [Set.Finite.mem_toFinset]
    exact ⟨x, Set.mem_singleton x, y, hy, subset_tsupport f (Function.mem_support.mpr hne)⟩
  have h_fin_tsum :
      (∑' γ : Γ, ∫ y in E, f (x⁻¹ * (γ : G) * θ y) * φ y ∂μG) =
        ∑ γ ∈ S, ∫ y in E, f (x⁻¹ * (γ : G) * θ y) * φ y ∂μG := by
    refine tsum_eq_sum fun γ hγS ↦ ?_
    have hzero : ∀ y ∈ E, f (x⁻¹ * (γ : G) * θ y) * φ y = 0 := by
      intro y hy
      by_contra hne
      have hne1 : f (x⁻¹ * (γ : G) * θ y) ≠ 0 := left_ne_zero_of_mul hne
      apply hγS
      rw [Set.Finite.mem_toFinset]
      exact ⟨x, Set.mem_singleton x, y, subset_closure hy,
        subset_tsupport f (Function.mem_support.mpr hne1)⟩
    rw [MeasureTheory.setIntegral_congr_fun hE_meas hzero, MeasureTheory.integral_zero]
  have h_int_each : ∀ γ ∈ S,
      MeasureTheory.IntegrableOn (fun y : G ↦ f (x⁻¹ * (γ : G) * θ y) * φ y) E μG := by
    intro γ _
    have hcont : Continuous (fun y : G ↦ f (x⁻¹ * (γ : G) * θ y) * φ y) :=
      (hf_cont.comp (continuous_const.mul θc.continuous)).mul hφ_cont
    exact (hcont.continuousOn.integrableOn_compact hE_comp).mono_set subset_closure
  rw [h_fin_tsum, ← MeasureTheory.integral_finsetSum S fun γ hγ ↦ h_int_each γ hγ]
  have h_sum_eq :
      ∫ y in E, (∑ γ ∈ S, f (x⁻¹ * (γ : G) * θ y) * φ y) ∂μG =
        ∫ y in E, twistedAutomorphicKernel Γ θ f x y * φ y ∂μG := by
    refine MeasureTheory.setIntegral_congr_fun hE_meas fun y hy ↦ ?_
    have hS' : twistedAutomorphicKernel Γ θ f x y = ∑ γ ∈ S, f (x⁻¹ * (γ : G) * θ y) :=
      hS y (subset_closure hy)
    rw [← Finset.sum_mul, ← hS']
  rw [h_sum_eq]
  have hF_inv : IsLeftSubgroupInvariant Γ (fun y ↦ twistedAutomorphicKernel Γ θ f x y * φ y) := by
    rw [isLeftSubgroupInvariant_iff]
    intro γ hγ y
    have hK : twistedAutomorphicKernel Γ θ f x ((γ : G) * y) =
        twistedAutomorphicKernel Γ θ f x y :=
      twistedAutomorphicKernel_mul_right Γ θ hΓ f ⟨γ, hγ⟩ x y
    have hφy : φ ((γ : G) * y) = φ y :=
      (isLeftSubgroupInvariant_iff Γ φ).mp hφ_inv γ hγ y
    change twistedAutomorphicKernel Γ θ f x ((γ : G) * y) * φ ((γ : G) * y) =
      twistedAutomorphicKernel Γ θ f x y * φ y
    rw [hK, hφy]
  have hF_meas : MeasureTheory.StronglyMeasurable
      (fun y : G ↦ twistedAutomorphicKernel Γ θ f x y * φ y) :=
    (((continuous_twistedAutomorphicKernel Γ θc hf_cont hf_supp).comp
      (continuous_const.prodMk continuous_id)).mul hφ_cont).stronglyMeasurable
  rw [← integral_rightCosetMeasure_eq_setIntegral_fundamentalDomain Γ μG hE_fd hF_meas hF_inv]
  congr 1
  funext q
  congr 1
  have hsec := MeasureTheory.rightCosetMk_borelRightCosetSection Γ q
  have hmk : (rightCosetQuotientEquiv Γ).symm q =
      Quotient.mk (QuotientGroup.rightRel Γ) (MeasureTheory.borelRightCosetSection Γ q) := by
    conv_lhs => rw [← hsec, rightCosetQuotientEquiv_symm_mk]
  rw [hmk, leftCosetEval_mk hφ_inv]

end TwistedKernelOperator

/-! ### 5. Non-Degenerate Discrete Reflection Witness -/

section Witnesses

/-- Concrete infinite discrete-group reflection witness on $(\mathrm{Multiplicative}\,\mathbb{Z},
\theta(x) = x^{-1})$: $\theta$-twisted conjugacy collapses to parity, $N_2(\gamma_0) = 1$,
the $\theta$-twisted centralizers at $1$ and $\gamma_0$ are trivial while the untwisted centralizer
is $\top$, and the twisted kernel differs from the untwisted kernel. -/
theorem exists_twistedAutomorphicKernel_multiplicativeInt_witness :
    let θ : Multiplicative ℤ ≃* Multiplicative ℤ :=
      { toFun := Inv.inv
        invFun := Inv.inv
        left_inv := inv_inv
        right_inv := inv_inv
        map_mul' := fun x y ↦ mul_comm x⁻¹ y⁻¹ ▸ _root_.mul_inv_rev x y }
    let Γ : Subgroup (Multiplicative ℤ) := ⊤
    let γ₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
    θ^[2] = id ∧
      twistedNormPow θ 2 γ₀ = 1 ∧
      twistedCentralizer θ (1 : Multiplicative ℤ) = ⊥ ∧
      twistedCentralizer θ γ₀ = ⊥ ∧
      twistedCentralizer (MulEquiv.refl (Multiplicative ℤ)) γ₀ = ⊤ ∧
      IsTwistedConjugate θ 1 (γ₀ * γ₀) ∧
      ¬ IsTwistedConjugate θ 1 γ₀ ∧
      automorphicKernel Γ (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ₀ ≠
        twistedAutomorphicKernel (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) θ
          (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ₀ := by
  let θ : Multiplicative ℤ ≃* Multiplicative ℤ :=
    { toFun := Inv.inv
      invFun := Inv.inv
      left_inv := inv_inv
      right_inv := inv_inv
      map_mul' := fun x y ↦ mul_comm x⁻¹ y⁻¹ ▸ _root_.mul_inv_rev x y }
  let Γ : Subgroup (Multiplicative ℤ) := ⊤
  let γ₀ : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    exact inv_inv x
  · simp
  · ext x
    rw [mem_twistedCentralizer_one_iff, Subgroup.mem_bot]
    constructor
    · intro h
      have hadd : -Multiplicative.toAdd x = Multiplicative.toAdd x :=
        congrArg Multiplicative.toAdd h
      have hz : Multiplicative.toAdd x = 0 := by omega
      exact Multiplicative.toAdd.injective hz
    · rintro rfl
      simp
  · ext x
    rw [mem_twistedCentralizer_iff, Subgroup.mem_bot]
    constructor
    · intro h
      have hadd : -Multiplicative.toAdd x + 1 + -Multiplicative.toAdd x = 1 :=
        congrArg Multiplicative.toAdd h
      have hz : Multiplicative.toAdd x = 0 := by omega
      exact Multiplicative.toAdd.injective hz
    · rintro rfl
      simp
  · ext x
    simp only [mem_twistedCentralizer_iff, MulEquiv.refl_apply, Subgroup.mem_top, iff_true]
    exact mul_right_comm x⁻¹ γ₀ x ▸ (inv_mul_cancel x).symm ▸ one_mul γ₀
  · refine ⟨γ₀⁻¹, ?_⟩
    dsimp [θ, γ₀]
    simp
  · rintro ⟨g, hg⟩
    have hadd : -Multiplicative.toAdd g + 0 + -Multiplicative.toAdd g = 1 :=
      congrArg Multiplicative.toAdd hg
    omega
  · have h1 : automorphicKernel Γ (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ₀ = 1 := by
      rw [automorphicKernel_def]
      have hsingle : (∑' x : Γ, Set.indicator ({1} : Set (Multiplicative ℤ))
          (fun _ ↦ (1 : ℂ)) (1⁻¹ * (x : Multiplicative ℤ) * γ₀)) =
          Set.indicator ({1} : Set (Multiplicative ℤ)) (fun _ ↦ (1 : ℂ))
            (1⁻¹ * ((⟨γ₀⁻¹, Subgroup.mem_top γ₀⁻¹⟩ : Γ) : Multiplicative ℤ) * γ₀) := by
        refine tsum_eq_single (⟨γ₀⁻¹, Subgroup.mem_top γ₀⁻¹⟩ : Γ) fun x hx ↦ ?_
        rw [Set.indicator_of_notMem]
        intro hmem
        apply hx
        apply Subtype.ext
        have : (x : Multiplicative ℤ) * γ₀ = 1 := by simpa using hmem
        exact eq_inv_of_mul_eq_one_left this
      simpa using hsingle
    have h2 : twistedAutomorphicKernel (Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))) θ
        (Set.indicator {1} (fun _ ↦ (1 : ℂ))) 1 γ₀ = 0 := by
      rw [twistedAutomorphicKernel_def]
      have hzero : ∀ x : Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)),
          Set.indicator ({1} : Set (Multiplicative ℤ)) (fun _ ↦ (1 : ℂ))
            (1⁻¹ * (x : Multiplicative ℤ) * θ γ₀) = 0 := by
        intro x
        rw [Set.indicator_of_notMem]
        intro hmem
        have hx : (x : Multiplicative ℤ) = γ₀ := by
          have : (x : Multiplicative ℤ) * γ₀⁻¹ = 1 := by simpa [θ] using hmem
          exact eq_of_mul_inv_eq_one this
        obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp x.2
        have hadd := congrArg Multiplicative.toAdd (hk.trans hx)
        simp only [γ₀, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at hadd
        omega
      simp_rw [hzero]
      exact tsum_zero
    rw [h1, h2]
    exact one_ne_zero

end Witnesses

end AutomorphicForm
