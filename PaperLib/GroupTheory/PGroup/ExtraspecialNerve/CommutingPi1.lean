module

public import PaperLib.AlgebraicTopology.SimplicialSet.CommutativeNerve
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.WittAut
public import Mathlib.GroupTheory.PresentedGroup

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Commuting-Torsion Fundamental Group and Plus-Type Computations

We define the commuting $d$-torsion fundamental group `CommutingTorsionPi1 d G`, establish its
canonical group isomorphism `CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup` to the
simplicial fundamental group `SSet.commutativeFundamentalGroup d G = π₁(N(ℤ_d, G))`, develop the
Mermin--Peres square and universal normal-form surjection machinery, and determine the exact
isomorphism types and $n = 1$ sharpness witness for `ExtraspecialPlus p n` at $p = 2$ and at odd
primes $p$.

## Main declarations

* `commutingTorsionRel`, `CommutingTorsionPi1`, `CommutingTorsionPi1.of`,
  `CommutingTorsionPi1.of_mul_of_commute`, `CommutingTorsionPi1.lift`,
  `CommutingTorsionPi1.hom_ext`, `CommutingTorsionPi1.eq_top_of_forall_of_mem`,
  `CommutingTorsionPi1.map`, `CommutingTorsionPi1.toGroup`, `CommutingTorsionPi1.toTwistedDiag`,
  `CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup`.
* `planeListProd`, `normalFormEval`, `surjective_normalFormEval`,
  `mulEquivOfSurjectiveAndNormalForm`.
* `ExtraspecialPlus.commutingTorsionPi1TwoMulEquiv`,
  `ExtraspecialPlus.commutativeFundamentalGroupTwoMulEquiv`,
  `ExtraspecialPlus.not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag`:
  `CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) ≃* ExtraspecialPlus 2 n` ($n \ge 2$).
* `ExtraspecialPlus.wignerCharHom`, `ExtraspecialPlus.wignerCharNerveHom`,
  `ExtraspecialPlus.wignerCharFundamentalGroupHom`,
  `ExtraspecialPlus.commutingTorsionPi1PrimeMulEquiv`,
  `ExtraspecialPlus.commutativeFundamentalGroupPrimeMulEquiv`,
  `ExtraspecialPlus.infinite_commutingTorsionPi1_three_one`,
  `ExtraspecialPlus.not_nonempty_commutingTorsionPi1_mulEquiv_twistedDiag_three_one`:
  `CommutingTorsionPi1 p (ExtraspecialPlus p n) ≃* twistedDiagSubgroup (ExtraspecialPlus p n)` for
  odd prime $p$ and $n \ge 2$, plus infiniteness at $p = 3, n = 1$.
-/

@[expose] public section

open scoped commutatorElement BigOperators Simplicial

private lemma single_ne_zero {α : Type*} [DecidableEq α] {β : Type*} [Zero β] {i k : α}
    (h : k ≠ i) (b : β) : Pi.single (M := fun _ ↦ β) i b k = 0 :=
  Pi.single_eq_of_ne (M := fun _ ↦ β) h b

/-! ### The commuting $d$-torsion fundamental group `CommutingTorsionPi1 d G` -/

section Presentation

/-- Defining relations of $\Gamma(\mathbb{Z}_d, G)$: $e_1 = 1$ and $e_g e_h e_{g h}^{-1} = 1$ for
commuting $d$-torsion pairs $g, h \in G$. -/
def commutingTorsionRel (d : ℕ) (G : Type*) [Group G] :
    Set (FreeGroup { g : G // g ^ d = 1 }) :=
  { r | r = FreeGroup.of ⟨1, one_pow d⟩ ∨
    ∃ (g h : { g : G // g ^ d = 1 }) (hcomm : Commute g.1 h.1),
      r = FreeGroup.of g * FreeGroup.of h *
        (FreeGroup.of ⟨g.1 * h.1, (hcomm.mul_pow d).trans (by rw [g.2, h.2, one_mul])⟩)⁻¹ }

theorem commutingTorsionRel_def (d : ℕ) (G : Type*) [Group G] :
    commutingTorsionRel d G =
      { r | r = FreeGroup.of ⟨1, one_pow d⟩ ∨
        ∃ (g h : { g : G // g ^ d = 1 }) (hcomm : Commute g.1 h.1),
          r = FreeGroup.of g * FreeGroup.of h *
            (FreeGroup.of ⟨g.1 * h.1,
              (hcomm.mul_pow d).trans (by rw [g.2, h.2, one_mul])⟩)⁻¹ } := rfl

/-- The commuting $d$-torsion fundamental group
$\Gamma(\mathbb{Z}_d, G) = \pi_1(N(\mathbb{Z}_d, G))$. -/
def CommutingTorsionPi1 (d : ℕ) (G : Type*) [Group G] : Type _ :=
  PresentedGroup (commutingTorsionRel d G)

instance (d : ℕ) (G : Type*) [Group G] : Group (CommutingTorsionPi1 d G) :=
  inferInstanceAs (Group (PresentedGroup (commutingTorsionRel d G)))

namespace CommutingTorsionPi1

section API

variable {d : ℕ} {G H : Type*} [Group G] [Group H]

/-- Canonical generator $e_g \in \Gamma(\mathbb{Z}_d, G)$ attached to `g : G` with `g ^ d = 1`. -/
def of (g : G) (hg : g ^ d = 1) : CommutingTorsionPi1 d G :=
  PresentedGroup.of (rels := commutingTorsionRel d G) ⟨g, hg⟩

theorem of_def (g : G) (hg : g ^ d = 1) :
    of (d := d) g hg = PresentedGroup.of (rels := commutingTorsionRel d G) ⟨g, hg⟩ := rfl

@[simp] theorem of_one : of (d := d) (1 : G) (one_pow d) = 1 :=
  PresentedGroup.one_of_mem (Or.inl rfl)

theorem of_mul_of_commute {g h : G} (hg : g ^ d = 1) (hh : h ^ d = 1) (hcomm : Commute g h) :
    of (d := d) g hg * of h hh =
      of (g * h) ((hcomm.mul_pow d).trans (by rw [hg, hh, one_mul])) :=
  eq_of_mul_inv_eq_one <| PresentedGroup.one_of_mem (Or.inr ⟨⟨g, hg⟩, ⟨h, hh⟩, hcomm, rfl⟩)

theorem commute_of {g h : G} (hg : g ^ d = 1) (hh : h ^ d = 1) (hcomm : Commute g h) :
    Commute (of (d := d) g hg) (of h hh) := by
  rw [Commute, SemiconjBy, of_mul_of_commute hg hh hcomm, of_mul_of_commute hh hg hcomm.symm]
  simp only [hcomm.eq]

theorem of_pow (g : G) (hg : g ^ d = 1) (k : ℕ) :
    (of (d := d) g hg) ^ k = of (g ^ k) (by rw [← pow_mul, mul_comm, pow_mul, hg, one_pow]) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, of_mul_of_commute _ hg (Commute.pow_self g k)]
    congr 1; exact (pow_succ g k).symm

@[simp] theorem of_pow_eq_one (g : G) (hg : g ^ d = 1) : (of (d := d) g hg) ^ d = 1 := by
  rw [of_pow]; convert of_one (d := d) (G := G)

theorem of_inv (g : G) (hg : g ^ d = 1) :
    (of (d := d) g hg)⁻¹ = of g⁻¹ (by rw [inv_pow, hg, inv_one]) := by
  apply inv_eq_of_mul_eq_one_right
  rw [of_mul_of_commute hg _ (Commute.inv_right (Commute.refl g))]
  convert of_one (d := d) (G := G); exact mul_inv_cancel g

/-- Universal property of `CommutingTorsionPi1 d G`. -/
def lift (f : ∀ g : G, g ^ d = 1 → H) (hone : f 1 (one_pow d) = 1)
    (hmul : ∀ (g h : G) (hg : g ^ d = 1) (hh : h ^ d = 1) (hcomm : Commute g h),
      f g hg * f h hh = f (g * h) ((hcomm.mul_pow d).trans (by rw [hg, hh, one_mul]))) :
    CommutingTorsionPi1 d G →* H :=
  PresentedGroup.toGroup (rels := commutingTorsionRel d G) (f := fun x ↦ f x.1 x.2) fun r hr ↦ by
    rcases hr with rfl | ⟨g, h, hcomm, rfl⟩
    · simpa using hone
    · simp [hmul g.1 h.1 g.2 h.2 hcomm]

@[simp, grind =] theorem lift_of (f : ∀ g : G, g ^ d = 1 → H) (hone : f 1 (one_pow d) = 1)
    (hmul : ∀ (g h : G) (hg : g ^ d = 1) (hh : h ^ d = 1) (hcomm : Commute g h),
      f g hg * f h hh = f (g * h) ((hcomm.mul_pow d).trans (by rw [hg, hh, one_mul])))
    (g : G) (hg : g ^ d = 1) : lift f hone hmul (of g hg) = f g hg := by
  unfold lift of; exact PresentedGroup.toGroup.of (x := (⟨g, hg⟩ : { g : G // g ^ d = 1 })) _

@[ext] theorem hom_ext {φ ψ : CommutingTorsionPi1 d G →* H}
    (h : ∀ (g : G) (hg : g ^ d = 1), φ (of g hg) = ψ (of g hg)) : φ = ψ := by
  apply QuotientGroup.monoidHom_ext; apply FreeGroup.ext_hom; rintro ⟨g, hg⟩; exact h g hg

/-- A subgroup of `CommutingTorsionPi1 d G` containing every generator `of g hg` is `⊤`. -/
theorem eq_top_of_forall_of_mem {K : Subgroup (CommutingTorsionPi1 d G)}
    (h : ∀ (g : G) (hg : g ^ d = 1), of g hg ∈ K) : K = ⊤ := by
  rw [eq_top_iff]; intro x _
  induction x using QuotientGroup.induction_on with | H w =>
  induction w using FreeGroup.induction_on with
  | one => exact one_mem K
  | of a => exact h a.1 a.2
  | inv_of a => exact inv_mem (h a.1 a.2)
  | mul _ _ hx hy => exact mul_mem (hx trivial) (hy trivial)

/-- Functoriality of `CommutingTorsionPi1 d` on group homomorphisms. -/
def map (φ : G →* H) : CommutingTorsionPi1 d G →* CommutingTorsionPi1 d H :=
  lift (fun g hg ↦ of (φ g) (by rw [← map_pow, hg, map_one]))
    (by convert of_one (d := d) (G := H); exact map_one φ)
    fun g h _ _ hcomm ↦ by
      rw [of_mul_of_commute _ _ (hcomm.map φ)]; congr 1; exact (map_mul φ g h).symm

@[simp, grind =] theorem map_of (φ : G →* H) (g : G) (hg : g ^ d = 1) :
    map (d := d) φ (of g hg) = of (φ g) (by rw [← map_pow, hg, map_one]) := lift_of _ _ _ g hg

end API

/-- Canonical homomorphism `CommutingTorsionPi1 d G →* G` sending `of g hg ↦ g`. -/
def toGroup (d : ℕ) (G : Type*) [Group G] : CommutingTorsionPi1 d G →* G :=
  lift (fun g _ ↦ g) rfl (fun _ _ _ _ _ ↦ rfl)

@[simp, grind =] theorem toGroup_of {d : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ d = 1) :
    toGroup d G (of g hg) = g := lift_of _ _ _ g hg

/-- Canonical homomorphism `CommutingTorsionPi1 d G →* twistedDiagSubgroup G` sending
`of g hg ↦ (g, g⁻¹)`. -/
def toTwistedDiag (d : ℕ) (G : Type*) [Group G] :
    CommutingTorsionPi1 d G →* twistedDiagSubgroup G :=
  lift (fun g _ ↦ ⟨(g, g⁻¹), mk_inv_mem_twistedDiagSubgroup g⟩) (by ext <;> simp)
    fun g h _ _ hcomm ↦ Subtype.ext (Prod.ext rfl (by
      change g⁻¹ * h⁻¹ = (g * h)⁻¹; rw [mul_inv_rev, hcomm.inv_inv.eq]))

@[simp, grind =] theorem toTwistedDiag_of {d : ℕ} {G : Type*} [Group G] (g : G) (hg : g ^ d = 1) :
    (toTwistedDiag d G (of g hg) : G × G) = (g, g⁻¹) := by unfold toTwistedDiag; rw [lift_of]

/-- Canonical forward homomorphism to `SSet.commutativeFundamentalGroup d G`. -/
def toCommutativeFundamentalGroup (d : ℕ) (G : Type*) [Group G] :
    CommutingTorsionPi1 d G →* SSet.commutativeFundamentalGroup d G :=
  lift (fun g hg ↦ SSet.pi1.of (SSet.commutativeNerve.edge g hg))
    (by rw [← SSet.commutativeNerve.σ_zero_pt]; exact SSet.pi1.of_σ_zero _)
    fun g h hg hh hcomm ↦ by
      have hτ :
          (SSet.pi1.of (SSet.commutativeNerve.edge g hg) : SSet.commutativeFundamentalGroup d G) *
            SSet.pi1.of (SSet.commutativeNerve.edge h hh) =
            SSet.pi1.of (SSet.commutativeNerve.edge (h * g)
              ((hcomm.symm.mul_pow d).trans (by rw [hh, hg, one_mul]))) := by
        simpa only [SSet.commutativeNerve.δ_zero_simplex₂, SSet.commutativeNerve.δ_two_simplex₂,
          SSet.commutativeNerve.δ_one_simplex₂] using
          SSet.pi1.of_δ_zero_mul_δ_two (SSet.commutativeNerve.simplex₂ h g hh hg hcomm.symm)
      refine hτ.trans ?_; congr 1
      apply SSet.CommutativeNerveSimplex.ext; funext k; fin_cases k; exact hcomm.symm.eq

@[simp] theorem toCommutativeFundamentalGroup_of {d : ℕ} {G : Type*} [Group G]
    (g : G) (hg : g ^ d = 1) :
    toCommutativeFundamentalGroup d G (of g hg) =
      SSet.pi1.of (SSet.commutativeNerve.edge g hg) := lift_of _ _ _ g hg

/-- Canonical inverse homomorphism from `SSet.commutativeFundamentalGroup d G`. -/
def ofCommutativeFundamentalGroup (d : ℕ) (G : Type*) [Group G] :
    SSet.commutativeFundamentalGroup d G →* CommutingTorsionPi1 d G :=
  SSet.pi1.lift (fun e ↦ of (d := d) (e.coords 0) (e.pow_eq_one 0)) fun τ ↦ by
    have h0 : ((SSet.commutativeNerve d G).δ 0 τ).coords 0 = τ.coords 1 :=
      SSet.commutativeNerve.δ_zero_coords τ 0
    have h2 : ((SSet.commutativeNerve d G).δ 2 τ).coords 0 = τ.coords 0 :=
      SSet.commutativeNerve.δ_last_coords τ 0
    have h1 : ((SSet.commutativeNerve d G).δ 1 τ).coords 0 = τ.coords 0 * τ.coords 1 := by
      simpa using SSet.commutativeNerve.δ_inner_coords (1 : Fin 3) τ 0
    rw [of_mul_of_commute _ _ (by rw [h0, h2]; exact τ.commute 1 0)]
    congr 1; rw [h0, h2, h1, (τ.commute 1 0).eq]

@[simp] theorem ofCommutativeFundamentalGroup_of {d : ℕ} {G : Type*} [Group G]
    (e : (SSet.commutativeNerve d G) _⦋1⦌) :
    ofCommutativeFundamentalGroup d G (SSet.pi1.of e) =
      of (d := d) (e.coords 0) (e.pow_eq_one 0) := SSet.pi1.lift_of _ _ e

/-- Canonical isomorphism `CommutingTorsionPi1 d G ≃* SSet.commutativeFundamentalGroup d G`. -/
def mulEquivCommutativeFundamentalGroup (d : ℕ) (G : Type*) [Group G] :
    CommutingTorsionPi1 d G ≃* SSet.commutativeFundamentalGroup d G where
  toFun := toCommutativeFundamentalGroup d G
  invFun := ofCommutativeFundamentalGroup d G
  left_inv x := by
    have h : (ofCommutativeFundamentalGroup d G).comp (toCommutativeFundamentalGroup d G) =
        MonoidHom.id _ := by
      ext g hg; change ofCommutativeFundamentalGroup d G
        (toCommutativeFundamentalGroup d G (of g hg)) = of g hg; simp
    exact congrFun (congrArg DFunLike.coe h) x
  right_inv y := by
    have h : (toCommutativeFundamentalGroup d G).comp (ofCommutativeFundamentalGroup d G) =
        MonoidHom.id _ := by
      apply SSet.pi1.hom_ext; intro e
      change toCommutativeFundamentalGroup d G
        (ofCommutativeFundamentalGroup d G (SSet.pi1.of e)) = SSet.pi1.of e
      rw [ofCommutativeFundamentalGroup_of, toCommutativeFundamentalGroup_of]
      congr 1; apply SSet.CommutativeNerveSimplex.ext; funext k; fin_cases k; rfl
    exact congrFun (congrArg DFunLike.coe h) y
  map_mul' := (toCommutativeFundamentalGroup d G).map_mul

@[simp, grind =] theorem mulEquivCommutativeFundamentalGroup_of {d : ℕ} {G : Type*} [Group G]
    (g : G) (hg : g ^ d = 1) :
    mulEquivCommutativeFundamentalGroup d G (of g hg) =
      SSet.pi1.of (SSet.commutativeNerve.edge g hg) := toCommutativeFundamentalGroup_of g hg

@[simp, grind =] theorem mulEquivCommutativeFundamentalGroup_symm_of {d : ℕ} {G : Type*} [Group G]
    (e : (SSet.commutativeNerve d G) _⦋1⦌) :
    (mulEquivCommutativeFundamentalGroup d G).symm (SSet.pi1.of e) =
      of (d := d) (e.coords 0) (e.pow_eq_one 0) := ofCommutativeFundamentalGroup_of e

@[simp] theorem toGroup_mulEquivCommutativeFundamentalGroup {d : ℕ} {G : Type*} [Group G]
    (x : CommutingTorsionPi1 d G) :
    SSet.commutativeFundamentalGroup.toGroup d G
      (mulEquivCommutativeFundamentalGroup d G x) = toGroup d G x := by
  have h : (SSet.commutativeFundamentalGroup.toGroup d G).comp
      (mulEquivCommutativeFundamentalGroup d G).toMonoidHom = toGroup d G := by ext g hg; simp
  exact congrFun (congrArg DFunLike.coe h) x

end CommutingTorsionPi1

end Presentation

/-! ### Commutator transfer, Mermin–Peres square, and universal normal-form bound -/

section Helpers

theorem commutatorElement_eq_of_commute_quad {Γ : Type*} [Group Γ] {a b c d : Γ}
    (hac : Commute a c) (had : Commute a d) (hbc : Commute b c) (hbd : Commute b d)
    (hdiag : Commute (a * d) (c * b)) : ⁅a, b⁆ = ⁅c, d⁆ := by
  have ha_comm : Commute a (c⁻¹ * d * c * d⁻¹) :=
    ((hac.inv_right.mul_right had).mul_right hac).mul_right had.inv_right
  have hc_comm : Commute c (b * a * b⁻¹ * a⁻¹) :=
    ((hbc.symm.mul_right hac.symm).mul_right hbc.symm.inv_right).mul_right hac.symm.inv_right
  have h1 : (c⁻¹ * d * c * d⁻¹) * (a * b) = b * a := by
    calc (c⁻¹ * d * c * d⁻¹) * (a * b) = a * (c⁻¹ * d * c * d⁻¹) * b := by
          rw [← mul_assoc, ha_comm.symm.eq]
      _ = c⁻¹ * (a * d * (c * b)) * d⁻¹ := by
          rw [show a * (c⁻¹ * d * c * d⁻¹) * b = (a * c⁻¹) * d * c * (d⁻¹ * b) by group,
            hac.inv_right.eq, hbd.symm.inv_left.eq]; group
      _ = b * a := by rw [hdiag.eq]; group
  have h2 : c⁻¹ * d * c * d⁻¹ = b * a * b⁻¹ * a⁻¹ := by
    calc c⁻¹ * d * c * d⁻¹ = (c⁻¹ * d * c * d⁻¹) * (a * b) * (a * b)⁻¹ := by group
      _ = b * a * b⁻¹ * a⁻¹ := by rw [h1]; group
  have h3 : ⁅c, d⁆⁻¹ = ⁅a, b⁆⁻¹ := by
    have hlhs : c * (c⁻¹ * d * c * d⁻¹) * c⁻¹ = ⁅c, d⁆⁻¹ := by rw [commutatorElement_def]; group
    have hrhs : c * (b * a * b⁻¹ * a⁻¹) * c⁻¹ = ⁅a, b⁆⁻¹ := by
      rw [hc_comm.eq, commutatorElement_def]; group
    rw [← hlhs, h2, hrhs]
  exact inv_injective h3.symm

theorem commutatorElement_pow_left_of_commute {Γ : Type*} [Group Γ] {x y : Γ}
    (hc : Commute ⁅x, y⁆ x) (k : ℕ) : ⁅x ^ k, y⁆ = ⁅x, y⁆ ^ k := by
  induction k with
  | zero => simp [commutatorElement_def]
  | succ k ih =>
    have hstep : ⁅x ^ k * x, y⁆ = x ^ k * ⁅x, y⁆ * (x ^ k)⁻¹ * ⁅x ^ k, y⁆ := by
      simp only [commutatorElement_def]; group
    rw [pow_succ, hstep, ih, (hc.pow_right k).symm.eq]
    calc ⁅x, y⁆ * x ^ k * (x ^ k)⁻¹ * ⁅x, y⁆ ^ k = ⁅x, y⁆ * ⁅x, y⁆ ^ k := by group
      _ = ⁅x, y⁆ ^ (k + 1) := (pow_succ' _ k).symm

theorem mul_pow_swap_of_commute {Γ : Type*} [Group Γ] {x y : Γ}
    (hcx : Commute ⁅x, y⁆ x) (k : ℕ) : y * x ^ k = (⁅x, y⁆⁻¹) ^ k * (x ^ k * y) := by
  have h1 := commutatorElement_pow_left_of_commute hcx k
  have hinv : y * x ^ k * y⁻¹ * (x ^ k)⁻¹ = (⁅x ^ k, y⁆)⁻¹ := by rw [commutatorElement_def]; group
  calc y * x ^ k = (y * x ^ k * y⁻¹ * (x ^ k)⁻¹) * (x ^ k * y) := by group
    _ = (⁅x, y⁆⁻¹) ^ k * (x ^ k * y) := by rw [hinv, h1, inv_pow]

/-- Mermin–Peres square commutator identity in `CommutingTorsionPi1 d G`. -/
theorem mermin_peres_commutator {d : ℕ} {G : Type*} [Group G] {x₁ y₁ x₂ y₂ z : G}
    (hx₁ : x₁ ^ d = 1) (hy₁ : y₁ ^ d = 1) (hx₂ : x₂ ^ d = 1) (hy₂ : y₂ ^ d = 1) (hz : z ^ d = 1)
    (hx1x2 : Commute x₁ x₂) (hy1y2 : Commute y₁ y₂)
    (hx1y2 : Commute x₁ y₂) (hx2y1 : Commute x₂ y₁)
    (hrow3 : Commute (x₁ * y₂) (x₂ * y₁)) (hcol3 : Commute (x₁ * x₂) (y₁ * y₂))
    (hz_center : z ∈ Subgroup.center G)
    (hprod : (x₁ * y₂) * (x₂ * y₁) = z * ((x₁ * x₂) * (y₁ * y₂))) :
    ⁅CommutingTorsionPi1.of (d := d) x₂ hx₂, CommutingTorsionPi1.of y₂ hy₂⁆ =
      (CommutingTorsionPi1.of z hz)⁻¹ := by
  have hz_c : ∀ g : G, Commute z g := fun g ↦ (Subgroup.mem_center_iff.mp hz_center g).symm
  have hx1y2_d : (x₁ * y₂) ^ d = 1 := (hx1y2.mul_pow d).trans (by rw [hx₁, hy₂, one_mul])
  have hx2y1_d : (x₂ * y₁) ^ d = 1 := (hx2y1.mul_pow d).trans (by rw [hx₂, hy₁, one_mul])
  have hx1x2_d : (x₁ * x₂) ^ d = 1 := (hx1x2.mul_pow d).trans (by rw [hx₁, hx₂, one_mul])
  have hy1y2_d : (y₁ * y₂) ^ d = 1 := (hy1y2.mul_pow d).trans (by rw [hy₁, hy₂, one_mul])
  have hcol_d : ((x₁ * x₂) * (y₁ * y₂)) ^ d = 1 :=
    (hcol3.mul_pow d).trans (by rw [hx1x2_d, hy1y2_d, one_mul])
  have heq : CommutingTorsionPi1.of (d := d) x₁ hx₁ * CommutingTorsionPi1.of y₂ hy₂ *
      (CommutingTorsionPi1.of x₂ hx₂ * CommutingTorsionPi1.of y₁ hy₁) =
      CommutingTorsionPi1.of z hz *
        (CommutingTorsionPi1.of x₁ hx₁ * CommutingTorsionPi1.of x₂ hx₂ *
          (CommutingTorsionPi1.of y₁ hy₁ * CommutingTorsionPi1.of y₂ hy₂)) := by
    rw [CommutingTorsionPi1.of_mul_of_commute hx₁ hy₂ hx1y2,
      CommutingTorsionPi1.of_mul_of_commute hx₂ hy₁ hx2y1,
      CommutingTorsionPi1.of_mul_of_commute hx1y2_d hx2y1_d hrow3,
      CommutingTorsionPi1.of_mul_of_commute hx₁ hx₂ hx1x2,
      CommutingTorsionPi1.of_mul_of_commute hy₁ hy₂ hy1y2,
      CommutingTorsionPi1.of_mul_of_commute hx1x2_d hy1y2_d hcol3,
      CommutingTorsionPi1.of_mul_of_commute hz hcol_d (hz_c _)]
    congr 1
  have hcz1 := CommutingTorsionPi1.commute_of (d := d) hz hx₁ (hz_c x₁)
  have hcy1y2 := CommutingTorsionPi1.commute_of (d := d) hy₁ hy₂ hy1y2
  have hswap : CommutingTorsionPi1.of (d := d) y₂ hy₂ * CommutingTorsionPi1.of x₂ hx₂ =
      CommutingTorsionPi1.of z hz * CommutingTorsionPi1.of x₂ hx₂ *
        CommutingTorsionPi1.of y₂ hy₂ := by
    refine mul_left_cancel (a := CommutingTorsionPi1.of x₁ hx₁)
      (mul_right_cancel (b := CommutingTorsionPi1.of y₁ hy₁) ?_)
    calc CommutingTorsionPi1.of (d := d) x₁ hx₁ *
          (CommutingTorsionPi1.of y₂ hy₂ * CommutingTorsionPi1.of x₂ hx₂) *
          CommutingTorsionPi1.of y₁ hy₁
        = CommutingTorsionPi1.of x₁ hx₁ * CommutingTorsionPi1.of y₂ hy₂ *
            (CommutingTorsionPi1.of x₂ hx₂ * CommutingTorsionPi1.of y₁ hy₁) := by group
      _ = (CommutingTorsionPi1.of z hz * CommutingTorsionPi1.of x₁ hx₁) *
            CommutingTorsionPi1.of x₂ hx₂ *
            (CommutingTorsionPi1.of y₁ hy₁ * CommutingTorsionPi1.of y₂ hy₂) := by rw [heq]; group
      _ = CommutingTorsionPi1.of x₁ hx₁ *
            (CommutingTorsionPi1.of z hz * CommutingTorsionPi1.of x₂ hx₂ *
              CommutingTorsionPi1.of y₂ hy₂) * CommutingTorsionPi1.of y₁ hy₁ := by
          rw [hcz1.eq, hcy1y2.eq]; group
  rw [commutatorElement_def]
  calc CommutingTorsionPi1.of (d := d) x₂ hx₂ * CommutingTorsionPi1.of y₂ hy₂ *
        (CommutingTorsionPi1.of x₂ hx₂)⁻¹ * (CommutingTorsionPi1.of y₂ hy₂)⁻¹
      = CommutingTorsionPi1.of x₂ hx₂ * CommutingTorsionPi1.of y₂ hy₂ *
          (CommutingTorsionPi1.of y₂ hy₂ * CommutingTorsionPi1.of x₂ hx₂)⁻¹ := by group
    _ = (CommutingTorsionPi1.of z hz)⁻¹ := by rw [hswap]; group

/-- Ordered plane product along `List.finRange n` in a non-commutative group `Γ`. -/
def planeListProd {Γ : Type*} [Group Γ] {p n : ℕ} (X Y : Fin n → Γ)
    (f : Fin n → Fin p × Fin p) : Γ :=
  ((List.finRange n).map fun i ↦ X i ^ (f i).1.1 * Y i ^ (f i).2.1).prod

private lemma mul_planeListProd_aux {Γ : Type*} [Group Γ] {p n : ℕ} (X Y : Fin n → Γ)
    (U Z : Γ) {i : Fin n} {f f' : Fin n → Fin p × Fin p}
    (hU : ∀ {j}, j ≠ i → Commute U (X j ^ (f j).1.1 * Y j ^ (f j).2.1))
    (hZ : ∀ j, Commute Z (X j ^ (f j).1.1 * Y j ^ (f j).2.1)) (hf' : ∀ j ≠ i, f' j = f j)
    (hstep : U * (X i ^ (f i).1.1 * Y i ^ (f i).2.1) = Z * (X i ^ (f' i).1.1 * Y i ^ (f' i).2.1)) :
    U * planeListProd X Y f = Z * planeListProd X Y f' := by
  have haux : ∀ (l : List (Fin n)), l.Nodup →
      (i ∈ l → U * (l.map fun j ↦ X j ^ (f j).1.1 * Y j ^ (f j).2.1).prod =
        Z * (l.map fun j ↦ X j ^ (f' j).1.1 * Y j ^ (f' j).2.1).prod) ∧
      (i ∉ l → (l.map fun j ↦ X j ^ (f' j).1.1 * Y j ^ (f' j).2.1).prod =
        (l.map fun j ↦ X j ^ (f j).1.1 * Y j ^ (f j).2.1).prod) := by
    intro l hnd; induction l with
    | nil => simp
    | cons b t ih =>
      obtain ⟨hbt, hndt⟩ := List.nodup_cons.mp hnd
      obtain ⟨ih_in, ih_out⟩ := ih hndt
      refine ⟨fun hmem ↦ ?_, fun hmem ↦ ?_⟩
      · simp only [List.map_cons, List.prod_cons]
        rcases List.mem_cons.mp hmem with rfl | hit
        · rw [ih_out hbt, ← mul_assoc, hstep, mul_assoc]
        · have hbi : b ≠ i := fun h ↦ hbt (h ▸ hit)
          rw [hf' b hbi, ← mul_assoc U, (hU hbi).eq, mul_assoc _ U, ih_in hit,
            ← mul_assoc _ Z, (hZ b).symm.eq, mul_assoc Z]
      · have hbi : b ≠ i := fun h ↦ hmem (by simp [h])
        simp only [List.map_cons, List.prod_cons, hf' b hbi,
          ih_out fun h ↦ hmem (List.mem_cons_of_mem _ h)]
  exact (haux (List.finRange n) (List.nodup_finRange n)).1 (List.mem_finRange i)

private lemma mul_planeListProd_X {Γ : Type*} [Group Γ] {p n : ℕ} (X Y : Fin n → Γ)
    (hXX : ∀ {i j}, i ≠ j → Commute (X i) (X j)) (hXY : ∀ {i j}, i ≠ j → Commute (X i) (Y j))
    (i : Fin n) (f : Fin n → Fin p × Fin p) (Z : Γ) (hZ : ∀ j, Commute Z (X j) ∧ Commute Z (Y j))
    (r : Fin p) (hpow : X i ^ ((f i).1.1 + 1) = Z * X i ^ r.1) :
    X i * planeListProd X Y f = Z * planeListProd X Y (Function.update f i (r, (f i).2)) :=
  mul_planeListProd_aux X Y (X i) Z
    (fun hji ↦ ((hXX hji.symm).pow_right _).mul_right ((hXY hji.symm).pow_right _))
    (fun j ↦ ((hZ j).1.pow_right _).mul_right ((hZ j).2.pow_right _))
    (fun j hj ↦ Function.update_of_ne hj _ f)
    (by rw [Function.update_self, ← mul_assoc, ← pow_succ', hpow, mul_assoc])

private lemma mul_planeListProd_Y {Γ : Type*} [Group Γ] {p n : ℕ} (X Y : Fin n → Γ)
    (hYY : ∀ {i j}, i ≠ j → Commute (Y i) (Y j)) (hXY : ∀ {i j}, i ≠ j → Commute (X i) (Y j))
    (i : Fin n) (f : Fin n → Fin p × Fin p) (Z : Γ) (hZ : ∀ j, Commute Z (X j) ∧ Commute Z (Y j))
    (s : Fin p)
    (hswap : Y i * (X i ^ (f i).1.1 * Y i ^ (f i).2.1) = Z * (X i ^ (f i).1.1 * Y i ^ s.1)) :
    Y i * planeListProd X Y f = Z * planeListProd X Y (Function.update f i ((f i).1, s)) :=
  mul_planeListProd_aux X Y (Y i) Z
    (fun hji ↦ (((hXY hji).symm).pow_right _).mul_right ((hYY hji.symm).pow_right _))
    (fun j ↦ ((hZ j).1.pow_right _).mul_right ((hZ j).2.pow_right _))
    (fun j hj ↦ Function.update_of_ne hj _ f) (by rwa [Function.update_self])

/-- Canonical normal-form evaluation map `(Fin m₁ × Fin m₂) × (Fin n → Fin p × Fin p) → Γ`. -/
def normalFormEval {Γ : Type*} [Group Γ] (m₁ m₂ p n : ℕ) (Z₁ Z₂ : Γ) (X Y : Fin n → Γ)
    (t : (Fin m₁ × Fin m₂) × (Fin n → Fin p × Fin p)) : Γ :=
  Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1 * planeListProd X Y t.2

/-- Universal normal-form surjection for symplectic central-product presentations. -/
theorem surjective_normalFormEval {Γ : Type*} [Group Γ]
    {m₁ m₂ p n : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hp : 0 < p)
    (Z₁ Z₂ : Γ) (X Y : Fin n → Γ)
    (hZ₁_ord : Z₁ ^ m₁ = 1) (hZ₂_ord : Z₂ ^ m₂ = 1) (hZ₁₂ : Commute Z₁ Z₂)
    (hZ₁X : ∀ i, Commute Z₁ (X i)) (hZ₁Y : ∀ i, Commute Z₁ (Y i))
    (hZ₂X : ∀ i, Commute Z₂ (X i)) (hZ₂Y : ∀ i, Commute Z₂ (Y i))
    (hXX : ∀ {i j}, i ≠ j → Commute (X i) (X j))
    (hYY : ∀ {i j}, i ≠ j → Commute (Y i) (Y j))
    (hXY : ∀ {i j}, i ≠ j → Commute (X i) (Y j))
    (hXp : ∀ i, ∃ a₁ a₂ : ℕ, X i ^ p = Z₁ ^ a₁ * Z₂ ^ a₂)
    (hYp : ∀ i, ∃ a₁ a₂ : ℕ, Y i ^ p = Z₁ ^ a₁ * Z₂ ^ a₂)
    (hcomm : ∀ i, ∃ a₁ a₂ : ℕ, ⁅X i, Y i⁆⁻¹ = Z₁ ^ a₁ * Z₂ ^ a₂)
    (hgen : Subgroup.closure ({Z₁, Z₂} ∪ Set.range X ∪ Set.range Y) = ⊤) :
    Function.Surjective (normalFormEval m₁ m₂ p n Z₁ Z₂ X Y) := by
  let nf := normalFormEval m₁ m₂ p n Z₁ Z₂ X Y
  have hZcomm : ∀ k₁ k₂ j, Commute (Z₁ ^ k₁ * Z₂ ^ k₂) (X j) ∧
      Commute (Z₁ ^ k₁ * Z₂ ^ k₂) (Y j) := fun k₁ k₂ j ↦
    ⟨((hZ₁X j).pow_left k₁).mul_left ((hZ₂X j).pow_left k₂),
     ((hZ₁Y j).pow_left k₁).mul_left ((hZ₂Y j).pow_left k₂)⟩
  have hZmul : ∀ a₁ a₂ b₁ b₂ : ℕ,
      (Z₁ ^ a₁ * Z₂ ^ a₂) * (Z₁ ^ b₁ * Z₂ ^ b₂) = Z₁ ^ (a₁ + b₁) * Z₂ ^ (a₂ + b₂) := by
    intro a₁ a₂ b₁ b₂; rw [pow_add, pow_add]
    calc (Z₁ ^ a₁ * Z₂ ^ a₂) * (Z₁ ^ b₁ * Z₂ ^ b₂)
        = Z₁ ^ a₁ * (Z₂ ^ a₂ * Z₁ ^ b₁) * Z₂ ^ b₂ := by group
      _ = Z₁ ^ a₁ * Z₁ ^ b₁ * (Z₂ ^ a₂ * Z₂ ^ b₂) := by
        rw [((hZ₁₂.symm.pow_left a₂).pow_right b₁).eq]; group
  have hZred : ∀ k₁ k₂ : ℕ, ∃ c : Fin m₁ × Fin m₂,
      Z₁ ^ k₁ * Z₂ ^ k₂ = Z₁ ^ c.1.1 * Z₂ ^ c.2.1 := fun k₁ k₂ ↦ by
    refine ⟨(⟨k₁ % m₁, Nat.mod_lt k₁ hm₁⟩, ⟨k₂ % m₂, Nat.mod_lt k₂ hm₂⟩), ?_⟩
    have h1 : Z₁ ^ k₁ = Z₁ ^ (k₁ % m₁) := by
      conv_lhs => rw [← Nat.div_add_mod k₁ m₁]
      rw [pow_add, pow_mul, hZ₁_ord, one_pow, one_mul]
    have h2 : Z₂ ^ k₂ = Z₂ ^ (k₂ % m₂) := by
      conv_lhs => rw [← Nat.div_add_mod k₂ m₂]
      rw [pow_add, pow_mul, hZ₂_ord, one_pow, one_mul]
    rw [h1, h2]
  have hmul_Z₁ : ∀ g ∈ Set.range nf, Z₁ * g ∈ Set.range nf := by
    rintro _ ⟨t, rfl⟩; obtain ⟨c, hc⟩ := hZred (1 + t.1.1.1) (0 + t.1.2.1)
    exact ⟨(c, t.2), by dsimp [nf, normalFormEval]; rw [← hc, ← hZmul, pow_one, pow_zero,
      mul_one, mul_assoc]⟩
  have hmul_Z₂ : ∀ g ∈ Set.range nf, Z₂ * g ∈ Set.range nf := by
    rintro _ ⟨t, rfl⟩; obtain ⟨c, hc⟩ := hZred (0 + t.1.1.1) (1 + t.1.2.1)
    exact ⟨(c, t.2), by dsimp [nf, normalFormEval]; rw [← hc, ← hZmul, pow_zero, pow_one,
      one_mul, mul_assoc]⟩
  have hmul_X : ∀ (i : Fin n), ∀ g ∈ Set.range nf, X i * g ∈ Set.range nf := by
    rintro i _ ⟨t, rfl⟩; obtain ⟨a₁, a₂, hXi_p⟩ := hXp i
    let k := (t.2 i).1.1 + 1; let r : Fin p := ⟨k % p, Nat.mod_lt k hp⟩
    have hXr : X i ^ k = (Z₁ ^ (a₁ * (k / p)) * Z₂ ^ (a₂ * (k / p))) * X i ^ r.1 := by
      conv_lhs => rw [← Nat.div_add_mod k p]
      rw [pow_add, pow_mul, hXi_p, ((hZ₁₂.pow_left a₁).pow_right a₂).mul_pow, ← pow_mul, ← pow_mul]
    obtain ⟨c, hc⟩ := hZred (t.1.1.1 + a₁ * (k / p)) (t.1.2.1 + a₂ * (k / p))
    refine ⟨(c, Function.update t.2 i (r, (t.2 i).2)), ?_⟩; dsimp only [nf, normalFormEval]
    calc Z₁ ^ c.1.1 * Z₂ ^ c.2.1 * planeListProd X Y (Function.update t.2 i (r, (t.2 i).2))
        = (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1) *
            ((Z₁ ^ (a₁ * (k / p)) * Z₂ ^ (a₂ * (k / p))) *
              planeListProd X Y (Function.update t.2 i (r, (t.2 i).2))) := by
          rw [← hc, ← hZmul, mul_assoc]
      _ = (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1) * (X i * planeListProd X Y t.2) := by
        rw [← mul_planeListProd_X X Y hXX hXY i t.2 _ (hZcomm _ _) r hXr]
      _ = X i * (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1 * planeListProd X Y t.2) := by
        rw [← mul_assoc (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1) (X i), (hZcomm _ _ i).1.eq, mul_assoc (X i)]
  have hmul_Y : ∀ (i : Fin n), ∀ g ∈ Set.range nf, Y i * g ∈ Set.range nf := by
    rintro i _ ⟨t, rfl⟩; obtain ⟨d₁, d₂, hd⟩ := hcomm i; obtain ⟨b₁, b₂, hYi_p⟩ := hYp i
    let k := (t.2 i).2.1 + 1; let s : Fin p := ⟨k % p, Nat.mod_lt k hp⟩
    have hYs : Y i ^ k = (Z₁ ^ (b₁ * (k / p)) * Z₂ ^ (b₂ * (k / p))) * Y i ^ s.1 := by
      conv_lhs => rw [← Nat.div_add_mod k p]
      rw [pow_add, pow_mul, hYi_p, ((hZ₁₂.pow_left b₁).pow_right b₂).mul_pow, ← pow_mul, ← pow_mul]
    have hcomm_Xi : Commute ⁅X i, Y i⁆ (X i) := by
      rw [show ⁅X i, Y i⁆ = (Z₁ ^ d₁ * Z₂ ^ d₂)⁻¹ from inv_injective (by rw [inv_inv, hd])]
      exact (hZcomm d₁ d₂ i).1.inv_left
    have hswap : Y i * (X i ^ (t.2 i).1.1 * Y i ^ (t.2 i).2.1) =
        (Z₁ ^ (d₁ * (t.2 i).1.1 + b₁ * (k / p)) * Z₂ ^ (d₂ * (t.2 i).1.1 + b₂ * (k / p))) *
          (X i ^ (t.2 i).1.1 * Y i ^ s.1) := by
      have h1 : Y i * X i ^ (t.2 i).1.1 =
          (Z₁ ^ (d₁ * (t.2 i).1.1) * Z₂ ^ (d₂ * (t.2 i).1.1)) * (X i ^ (t.2 i).1.1 * Y i) := by
        rw [mul_pow_swap_of_commute hcomm_Xi, hd,
          ((hZ₁₂.pow_left d₁).pow_right d₂).mul_pow, ← pow_mul, ← pow_mul]
      have h2 : Y i * Y i ^ (t.2 i).2.1 =
          (Z₁ ^ (b₁ * (k / p)) * Z₂ ^ (b₂ * (k / p))) * Y i ^ s.1 := by rw [← pow_succ', hYs]
      have hcZb : Commute (Z₁ ^ (b₁ * (k / p)) * Z₂ ^ (b₂ * (k / p))) (X i ^ (t.2 i).1.1) :=
        (hZcomm _ _ i).1.pow_right _
      calc Y i * (X i ^ (t.2 i).1.1 * Y i ^ (t.2 i).2.1)
          = (Y i * X i ^ (t.2 i).1.1) * Y i ^ (t.2 i).2.1 := by group
        _ = (Z₁ ^ (d₁ * (t.2 i).1.1) * Z₂ ^ (d₂ * (t.2 i).1.1)) *
              X i ^ (t.2 i).1.1 * (Y i * Y i ^ (t.2 i).2.1) := by rw [h1]; group
        _ = (Z₁ ^ (d₁ * (t.2 i).1.1) * Z₂ ^ (d₂ * (t.2 i).1.1)) *
              (X i ^ (t.2 i).1.1 * (Z₁ ^ (b₁ * (k / p)) * Z₂ ^ (b₂ * (k / p)))) * Y i ^ s.1 := by
            rw [h2]; group
        _ = ((Z₁ ^ (d₁ * (t.2 i).1.1) * Z₂ ^ (d₂ * (t.2 i).1.1)) *
              (Z₁ ^ (b₁ * (k / p)) * Z₂ ^ (b₂ * (k / p)))) *
              (X i ^ (t.2 i).1.1 * Y i ^ s.1) := by rw [hcZb.symm.eq]; group
        _ = _ := by rw [hZmul]
    obtain ⟨c, hc⟩ := hZred (t.1.1.1 + (d₁ * (t.2 i).1.1 + b₁ * (k / p)))
      (t.1.2.1 + (d₂ * (t.2 i).1.1 + b₂ * (k / p)))
    refine ⟨(c, Function.update t.2 i ((t.2 i).1, s)), ?_⟩; dsimp only [nf, normalFormEval]
    calc Z₁ ^ c.1.1 * Z₂ ^ c.2.1 * planeListProd X Y (Function.update t.2 i ((t.2 i).1, s))
        = (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1) *
            ((Z₁ ^ (d₁ * (t.2 i).1.1 + b₁ * (k / p)) *
                Z₂ ^ (d₂ * (t.2 i).1.1 + b₂ * (k / p))) *
              planeListProd X Y (Function.update t.2 i ((t.2 i).1, s))) := by
          rw [← hc, ← hZmul, mul_assoc]
      _ = (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1) * (Y i * planeListProd X Y t.2) := by
        rw [← mul_planeListProd_Y X Y hYY hXY i t.2 _ (hZcomm _ _) s hswap]
      _ = Y i * (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1 * planeListProd X Y t.2) := by
        rw [← mul_assoc (Z₁ ^ t.1.1.1 * Z₂ ^ t.1.2.1) (Y i), (hZcomm _ _ i).2.eq, mul_assoc (Y i)]
  have hpow_closed : ∀ (s : Γ), (∀ g ∈ Set.range nf, s * g ∈ Set.range nf) →
      ∀ (k : ℕ), ∀ g ∈ Set.range nf, s ^ k * g ∈ Set.range nf := fun s hs k ↦ by
    induction k with
    | zero => intro g hg; simpa using hg
    | succ k ih => intro g hg; rw [pow_succ', mul_assoc]; exact hs _ (ih g hg)
  have hinv_closed : ∀ (s : Γ) (N : ℕ), 0 < N → s ^ N = 1 →
      (∀ g ∈ Set.range nf, s * g ∈ Set.range nf) →
      ∀ g ∈ Set.range nf, s⁻¹ * g ∈ Set.range nf := fun s N hN hord hs g hg ↦ by
    rw [show s⁻¹ = s ^ (N - 1) from inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel hN, hord])]
    exact hpow_closed s hs (N - 1) g hg
  let K : Subgroup Γ :=
    { carrier := { x : Γ | (∀ g ∈ Set.range nf, x * g ∈ Set.range nf) ∧
          (∀ g ∈ Set.range nf, x⁻¹ * g ∈ Set.range nf) }
      one_mem' := ⟨fun g hg ↦ by simpa using hg, fun g hg ↦ by simpa using hg⟩
      mul_mem' := fun {a b} ha hb ↦
        ⟨fun g hg ↦ by rw [mul_assoc]; exact ha.1 _ (hb.1 g hg),
         fun g hg ↦ by rw [mul_inv_rev, mul_assoc]; exact hb.2 _ (ha.2 g hg)⟩
      inv_mem' := fun {a} ha ↦ ⟨ha.2, fun g hg ↦ by rw [inv_inv]; exact ha.1 g hg⟩ }
  have hle : {Z₁, Z₂} ∪ Set.range X ∪ Set.range Y ≤ (K : Set Γ) := by
    rintro x ((hxZ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · rcases Set.mem_insert_iff.mp hxZ with hx1 | hx2
      · rw [hx1]; exact ⟨hmul_Z₁, hinv_closed Z₁ m₁ hm₁ hZ₁_ord hmul_Z₁⟩
      · rw [Set.mem_singleton_iff.mp hx2]
        exact ⟨hmul_Z₂, hinv_closed Z₂ m₂ hm₂ hZ₂_ord hmul_Z₂⟩
    · obtain ⟨a₁, a₂, hXi_p⟩ := hXp i
      have hord : X i ^ (p * (m₁ * m₂)) = 1 := by
        rw [pow_mul, hXi_p, ((hZ₁₂.pow_left a₁).pow_right a₂).mul_pow, ← pow_mul, ← pow_mul,
          show a₁ * (m₁ * m₂) = m₁ * (a₁ * m₂) by ring, pow_mul, hZ₁_ord, one_pow, one_mul,
          show a₂ * (m₁ * m₂) = m₂ * (a₂ * m₁) by ring, pow_mul, hZ₂_ord, one_pow]
      exact ⟨hmul_X i, hinv_closed (X i) _ (Nat.mul_pos hp (Nat.mul_pos hm₁ hm₂)) hord (hmul_X i)⟩
    · obtain ⟨b₁, b₂, hYi_p⟩ := hYp i
      have hord : Y i ^ (p * (m₁ * m₂)) = 1 := by
        rw [pow_mul, hYi_p, ((hZ₁₂.pow_left b₁).pow_right b₂).mul_pow, ← pow_mul, ← pow_mul,
          show b₁ * (m₁ * m₂) = m₁ * (b₁ * m₂) by ring, pow_mul, hZ₁_ord, one_pow, one_mul,
          show b₂ * (m₁ * m₂) = m₂ * (b₂ * m₁) by ring, pow_mul, hZ₂_ord, one_pow]
      exact ⟨hmul_Y i, hinv_closed (Y i) _ (Nat.mul_pos hp (Nat.mul_pos hm₁ hm₂)) hord (hmul_Y i)⟩
  have hKtop : K = ⊤ := top_unique (hgen ▸ (Subgroup.closure_le (K := K)).mpr hle)
  have hone_nf : (1 : Γ) ∈ Set.range nf :=
    ⟨((⟨0, hm₁⟩, ⟨0, hm₂⟩), fun _ ↦ (⟨0, hp⟩, ⟨0, hp⟩)), by
      dsimp only [nf, normalFormEval, planeListProd]; simp⟩
  intro g; simpa using (show g ∈ K from hKtop ▸ Subgroup.mem_top g).1 1 hone_nf

/-- Surjective homomorphism onto a finite group of matching normal-form bound is an isomorphism. -/
noncomputable def mulEquivOfSurjectiveAndNormalForm {Γ Q : Type*} [Group Γ] [Group Q]
    [Fintype Q] (φ : Γ →* Q) (hsurj : Function.Surjective φ) {m₁ m₂ p n : ℕ}
    (nf : (Fin m₁ × Fin m₂) × (Fin n → Fin p × Fin p) → Γ) (hnf_surj : Function.Surjective nf)
    (hcard : m₁ * m₂ * p ^ (2 * n) ≤ Fintype.card Q) : Γ ≃* Q := by
  have hD : Fintype.card ((Fin m₁ × Fin m₂) × (Fin n → Fin p × Fin p)) =
      m₁ * m₂ * p ^ (2 * n) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]; ring
  have hbij : Function.Bijective (φ ∘ nf) := by
    rw [Fintype.bijective_iff_surjective_and_card]
    exact ⟨hsurj.comp hnf_surj, le_antisymm (hD.trans_le hcard)
      (Fintype.card_le_of_surjective (φ ∘ nf) (hsurj.comp hnf_surj))⟩
  refine MulEquiv.ofBijective φ ⟨fun x y hxy ↦ ?_, hsurj⟩
  obtain ⟨a, rfl⟩ := hnf_surj x; obtain ⟨b, rfl⟩ := hnf_surj y; exact congrArg nf (hbij.1 hxy)

/-- Every symplectic vector `v : Fin n → ZMod 2 × ZMod 2` lies in the `vec`-image of a product of
plane generators `X k, Y k`. -/
theorem exists_planeGen_vec_two {n : ℕ} {Γ G : Type*} [Group Γ] [Group G] (φ : Γ →* G)
    (vfun : G → Fin n → ZMod 2 × ZMod 2) (hv_one : vfun 1 = 0)
    (hv_mul : ∀ a b, vfun (a * b) = vfun a + vfun b) (X Y : Fin n → Γ)
    (hX : ∀ k, vfun (φ (X k)) = Pi.single k (1, 0))
    (hY : ∀ k, vfun (φ (Y k)) = Pi.single k (0, 1))
    (v : Fin n → ZMod 2 × ZMod 2) : ∃ x : Γ, vfun (φ x) = v := by
  have hsingle : ∀ k : Fin n, ∃ x : Γ, vfun (φ x) = Pi.single k (v k) := fun k ↦ by
    rcases zmod_two_eq_zero_or_one (v k).1 with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (v k).2 with h2 | h2
    · exact ⟨1, by
        rw [map_one, hv_one, show v k = 0 from Prod.ext h1 h2, Pi.single_zero]⟩
    · exact ⟨Y k, by rw [hY k, show v k = (0, 1) from Prod.ext h1 h2]⟩
    · exact ⟨X k, by rw [hX k, show v k = (1, 0) from Prod.ext h1 h2]⟩
    · refine ⟨Y k * X k, ?_⟩
      rw [map_mul, hv_mul, hY k, hX k, show v k = (1, 1) from Prod.ext h1 h2]
      funext i; simp only [Pi.add_apply]
      by_cases hik : i = k
      · subst hik; simp only [Pi.single_eq_same]; decide
      · simp [single_ne_zero hik ((0 : ZMod 2), (1 : ZMod 2)),
          single_ne_zero hik ((1 : ZMod 2), (0 : ZMod 2)),
          single_ne_zero hik ((1 : ZMod 2), (1 : ZMod 2))]
  suffices hall : ∀ s : Finset (Fin n), ∃ x : Γ,
      vfun (φ x) = fun k ↦ if k ∈ s then v k else 0 by
    obtain ⟨x, hx⟩ := hall Finset.univ; exact ⟨x, by simpa using hx⟩
  intro s; induction s using Finset.cons_induction with
  | empty => exact ⟨1, funext fun k ↦ by rw [map_one, hv_one]; rfl⟩
  | cons a s has ih =>
    obtain ⟨xs, hxs⟩ := ih; obtain ⟨xa, hxa⟩ := hsingle a
    refine ⟨xa * xs, funext fun k ↦ ?_⟩
    rw [map_mul, hv_mul, hxa, hxs]; simp only [Pi.add_apply, Finset.mem_cons]
    by_cases hka : k = a
    · subst hka; simp [has]
    · change Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) a (v a) k +
        (if k ∈ s then v k else 0) = if k = a ∨ k ∈ s then v k else 0
      rw [single_ne_zero hka, zero_add, if_congr (or_iff_right hka) rfl rfl]

end Helpers

/-! ### `ExtraspecialPlus 2 n` (`p = 2`, $n \ge 2$) and odd prime `p` ($n \ge 2$ and $n = 1$) -/

namespace ExtraspecialPlus

section CharTwo

theorem mermin_peres_plus_two {d n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (hxi : (xGen 2 i : ExtraspecialPlus 2 n) ^ d = 1)
    (hyi : (yGen 2 i : ExtraspecialPlus 2 n) ^ d = 1)
    (hxj : (xGen 2 j : ExtraspecialPlus 2 n) ^ d = 1)
    (hyj : (yGen 2 j : ExtraspecialPlus 2 n) ^ d = 1)
    (hz : (centralGen 2 n) ^ d = 1) :
    ⁅CommutingTorsionPi1.of (d := d) (xGen 2 j) hxj,
      CommutingTorsionPi1.of (yGen 2 j) hyj⁆ = CommutingTorsionPi1.of (centralGen 2 n) hz := by
  have hrow3 : Commute (xGen 2 i * yGen 2 j) (xGen 2 j * yGen 2 i) := by
    rw [commute_iff, stdSympBilin_def]
    simp only [mul_vec, xGen_vec, yGen_vec, symplecticCocycle_add_left,
      symplecticCocycle_add_right, symplecticCocycle_single_ne hij,
      symplecticCocycle_single_ne hij.symm, symplecticCocycle_single_self]; decide
  have hcol3 : Commute (xGen 2 i * xGen 2 j) (yGen 2 i * yGen 2 j) := by
    rw [commute_iff, stdSympBilin_def]
    simp only [mul_vec, xGen_vec, yGen_vec, symplecticCocycle_add_left,
      symplecticCocycle_add_right, symplecticCocycle_single_ne hij,
      symplecticCocycle_single_ne hij.symm, symplecticCocycle_single_self]; decide
  have hprod : (xGen 2 i * yGen 2 j) * (xGen 2 j * yGen 2 i) =
      centralGen 2 n * ((xGen 2 i * xGen 2 j) * (yGen 2 i * yGen 2 j)) := by
    refine ExtraspecialPlus.ext (funext fun k ↦ by
      simp only [mul_vec, centralGen_vec, xGen_vec, yGen_vec, Pi.add_apply, Pi.zero_apply]
      ext <;> simp <;> ring) ?_
    simp only [mul_z, mul_vec, centralGen_z, centralGen_vec, xGen_vec, yGen_vec, xGen_z, yGen_z,
      symplecticCocycle_zero_left, symplecticCocycle_add_left, symplecticCocycle_add_right,
      symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm,
      symplecticCocycle_single_self]; decide
  have hmp := mermin_peres_commutator hxi hyi hxj hyj hz
    (commute_xGen_xGen i j) (commute_yGen_yGen i j)
    (commute_xGen_yGen_of_ne hij) (commute_xGen_yGen_of_ne hij.symm)
    hrow3 hcol3 centralGen_mem_center hprod
  refine hmp.trans (inv_eq_of_mul_eq_one_right ?_)
  rw [← sq, CommutingTorsionPi1.of_pow]
  convert CommutingTorsionPi1.of_one (d := d) (G := ExtraspecialPlus 2 n)
  exact centralGen_sq_two n

/-- Every involution generator `of g hg` in `CommutingTorsionPi1 2 (ExtraspecialPlus 2 n)` belongs
to the subgroup generated by `centralGen 2 n`, `xGen 2 i`, and `yGen 2 i`. -/
theorem of_mem_planeClosure_two {n : ℕ} (g : ExtraspecialPlus 2 n) (hg : g ^ 2 = 1) :
    let Z := CommutingTorsionPi1.of (d := 2) (centralGen 2 n) (centralGen_sq_two n)
    let X : Fin n → CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) :=
      fun i ↦ CommutingTorsionPi1.of (xGen 2 i) (xGen_sq_two i)
    let Y : Fin n → CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) :=
      fun i ↦ CommutingTorsionPi1.of (yGen 2 i) (yGen_sq_two i)
    CommutingTorsionPi1.of g hg ∈ Subgroup.closure ({Z, 1} ∪ Set.range X ∪ Set.range Y) := by
  intro Z X Y
  let H := Subgroup.closure ({Z, (1 : CommutingTorsionPi1 2 (ExtraspecialPlus 2 n))} ∪
    Set.range X ∪ Set.range Y)
  have hZ_mem : Z ∈ H := Subgroup.subset_closure (Or.inl (Or.inl (Set.mem_insert _ _)))
  have hX_mem : ∀ i, X i ∈ H := fun i ↦ Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  have hY_mem : ∀ i, Y i ∈ H := fun i ↦ Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  suffices hsupp : ∀ (m : ℕ) (w : ExtraspecialPlus 2 n) (hw : w ^ 2 = 1),
      (Finset.univ.filter fun k ↦ w.vec k ≠ 0).card ≤ m →
      CommutingTorsionPi1.of (d := 2) w hw ∈ H from hsupp _ g hg le_rfl
  intro m; induction m with
  | zero =>
    intro w hw hcard
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hwv : w.vec = 0 := funext fun k ↦ by
      by_contra hk; exact Finset.notMem_empty k (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    rcases zmod_two_eq_zero_or_one w.z with hwz | hwz
    · have hw1 : w = 1 := ExtraspecialPlus.ext hwv hwz; subst hw1; simp
    · convert hZ_mem using 1; congr 1; exact ExtraspecialPlus.ext hwv hwz
  | succ m ih =>
    intro w hw hcard
    let S := Finset.univ.filter fun k ↦ w.vec k ≠ 0
    have hScard_le : S.card ≤ m + 1 := hcard
    by_cases hS0 : S.card ≤ m
    · exact ih w hw hS0
    have hSpos : 0 < S.card := by omega
    by_cases hex_iso : ∃ i ∈ S, (w.vec i).1 * (w.vec i).2 = 0
    · obtain ⟨i, hiS, hiso⟩ := hex_iso
      have hwi_ne : w.vec i ≠ 0 := (Finset.mem_filter.mp hiS).2
      let v : ExtraspecialPlus 2 n := ⟨Pi.single i (w.vec i), 0⟩
      have hv_sq : v ^ 2 = 1 := by
        rw [sq_eq_two]; refine ExtraspecialPlus.ext rfl ?_
        change symplecticCocycle 2 n (Pi.single i (w.vec i)) (Pi.single i (w.vec i)) = 0
        rw [symplecticCocycle_single_self, hiso]
      have hv_H : CommutingTorsionPi1.of (d := 2) v hv_sq ∈ H := by
        rcases zmod_two_eq_zero_or_one (w.vec i).1 with h1 | h1 <;>
          rcases zmod_two_eq_zero_or_one (w.vec i).2 with h2 | h2
        · exact absurd (Prod.ext h1 h2) hwi_ne
        · have h01 : w.vec i = (0, 1) := Prod.ext h1 h2
          convert hY_mem i using 1; congr 1
          exact ExtraspecialPlus.ext (by simp [v, yGen_vec, h01]) rfl
        · have h10 : w.vec i = (1, 0) := Prod.ext h1 h2
          convert hX_mem i using 1; congr 1
          exact ExtraspecialPlus.ext (by simp [v, xGen_vec, h10]) rfl
        · simp [h1, h2] at hiso
      let r : ExtraspecialPlus 2 n := ⟨fun k ↦ if k = i then 0 else w.vec k, w.z⟩
      have hdisj : ∀ k, v.vec k = 0 ∨ r.vec k = 0 := fun k ↦ by
        by_cases hk : k = i <;> [exact Or.inr (by simp [r, hk]);
          exact Or.inl (single_ne_zero hk (w.vec i))]
      have hcomm_vr : Commute v r := (commute_iff v r).mpr (stdSympBilin_disjoint_support hdisj)
      have hvr_eq : v * r = w := ExtraspecialPlus.ext
        (funext fun k ↦ by
          change Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) i (w.vec i) k +
              (if k = i then 0 else w.vec k) = w.vec k
          by_cases hk : k = i <;> [simp [hk];
            rw [single_ne_zero hk (w.vec i), zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hk]])
        (by change (0 : ZMod 2) + w.z + symplecticCocycle 2 n v.vec r.vec = w.z
            rw [symplecticCocycle_disjoint_support hdisj]; ring)
      have hr_sq : r ^ 2 = 1 := by
        have h := (hcomm_vr.mul_pow 2).symm.trans (hvr_eq ▸ hw); rwa [hv_sq, one_mul] at h
      have hr_card : (Finset.univ.filter fun k ↦ r.vec k ≠ 0).card ≤ m := by
        have hsub : (Finset.univ.filter fun k ↦ r.vec k ≠ 0) ⊆ S.erase i := fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r] at hk
          by_cases hki : k = i <;> [simp [hki] at hk;
            exact Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
              simpa [hki] using hk⟩⟩]
        have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hiS); omega
      rw [show CommutingTorsionPi1.of (d := 2) w hw =
          CommutingTorsionPi1.of v hv_sq * CommutingTorsionPi1.of r hr_sq by
        rw [CommutingTorsionPi1.of_mul_of_commute hv_sq hr_sq hcomm_vr]; congr 1; exact hvr_eq.symm]
      exact mul_mem hv_H (ih r hr_sq hr_card)
    · push Not at hex_iso
      have h11 : ∀ k ∈ S, w.vec k = (1, 1) := fun k hk ↦ by
        have hne := hex_iso k hk
        rcases zmod_two_eq_zero_or_one (w.vec k).1 with h1 | h1 <;>
          rcases zmod_two_eq_zero_or_one (w.vec k).2 with h2 | h2
        · simp [h1] at hne
        · simp [h1] at hne
        · simp [h2] at hne
        · exact Prod.ext h1 h2
      have hQ0 : symplecticCocycle 2 n w.vec w.vec = 0 := by
        simpa [sq_eq_two] using congrArg ExtraspecialPlus.z hw
      have hScard_gt1 : 1 < S.card := by
        by_contra hle1
        obtain ⟨i, hi_eq⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        have hiS : i ∈ S := hi_eq ▸ Finset.mem_singleton_self i
        have hQ1 : symplecticCocycle 2 n w.vec w.vec = 1 := by
          rw [symplecticCocycle_def, Finset.sum_eq_single i]
          · simp [h11 i hiS]
          · intro k _ hki
            have hk0 : w.vec k = 0 := by
              by_contra hne
              exact hki (Finset.mem_singleton.mp (hi_eq ▸
                Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩))
            simp [hk0]
          · intro h; exact absurd (Finset.mem_univ i) h
        exact absurd (hQ0 ▸ hQ1) (by decide)
      obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp hScard_gt1
      let u₁ := xGen 2 i * xGen 2 j; let u₂ := yGen 2 i * yGen 2 j
      have hu₁_sq : u₁ ^ 2 = 1 :=
        ((commute_xGen_xGen i j).mul_pow 2).trans (by rw [xGen_sq_two, xGen_sq_two, one_mul])
      have hu₂_sq : u₂ ^ 2 = 1 :=
        ((commute_yGen_yGen i j).mul_pow 2).trans (by rw [yGen_sq_two, yGen_sq_two, one_mul])
      have hu₁_H : CommutingTorsionPi1.of (d := 2) u₁ hu₁_sq ∈ H := by
        rw [(CommutingTorsionPi1.of_mul_of_commute (xGen_sq_two i) (xGen_sq_two j)
          (commute_xGen_xGen i j)).symm]; exact mul_mem (hX_mem i) (hX_mem j)
      have hu₂_H : CommutingTorsionPi1.of (d := 2) u₂ hu₂_sq ∈ H := by
        rw [(CommutingTorsionPi1.of_mul_of_commute (yGen_sq_two i) (yGen_sq_two j)
          (commute_yGen_yGen i j)).symm]; exact mul_mem (hY_mem i) (hY_mem j)
      have hcomm_u12 : Commute u₁ u₂ := by
        rw [commute_iff, stdSympBilin_def]
        simp only [u₁, u₂, mul_vec, xGen_vec, yGen_vec, symplecticCocycle_add_left,
          symplecticCocycle_add_right, symplecticCocycle_single_ne hij,
          symplecticCocycle_single_ne hij.symm, symplecticCocycle_single_self]; decide
      let p12 := u₁ * u₂
      have hp12_sq : p12 ^ 2 = 1 := (hcomm_u12.mul_pow 2).trans (by rw [hu₁_sq, hu₂_sq, one_mul])
      have hp12_H : CommutingTorsionPi1.of (d := 2) p12 hp12_sq ∈ H := by
        rw [(CommutingTorsionPi1.of_mul_of_commute hu₁_sq hu₂_sq hcomm_u12).symm]
        exact mul_mem hu₁_H hu₂_H
      have hp12_eq : p12 = ⟨Pi.single i (1, 1) + Pi.single j (1, 1), 0⟩ := by
        refine ExtraspecialPlus.ext (funext fun k ↦ ?_) ?_
        · simp only [p12, u₁, u₂, mul_vec, xGen_vec, yGen_vec, Pi.add_apply]
          by_cases hki : k = i
          · subst hki
            simp only [Pi.single_eq_same, single_ne_zero hij ((1 : ZMod 2), (0 : ZMod 2)),
              single_ne_zero hij ((0 : ZMod 2), (1 : ZMod 2)),
              single_ne_zero hij ((1 : ZMod 2), (1 : ZMod 2))]; decide
          · by_cases hkj : k = j
            · subst hkj; simp only [Pi.single_eq_same,
                single_ne_zero hki ((1 : ZMod 2), (0 : ZMod 2)),
                single_ne_zero hki ((0 : ZMod 2), (1 : ZMod 2)),
                single_ne_zero hki ((1 : ZMod 2), (1 : ZMod 2))]; decide
            · simp [single_ne_zero hki ((1 : ZMod 2), (0 : ZMod 2)),
                single_ne_zero hkj ((1 : ZMod 2), (0 : ZMod 2)),
                single_ne_zero hki ((0 : ZMod 2), (1 : ZMod 2)),
                single_ne_zero hkj ((0 : ZMod 2), (1 : ZMod 2)),
                single_ne_zero hki ((1 : ZMod 2), (1 : ZMod 2)),
                single_ne_zero hkj ((1 : ZMod 2), (1 : ZMod 2))]
        · simp only [p12, u₁, u₂, mul_z, mul_vec, xGen_vec, yGen_vec, xGen_z, yGen_z,
            symplecticCocycle_add_left, symplecticCocycle_add_right,
            symplecticCocycle_single_ne hij, symplecticCocycle_single_ne hij.symm,
            symplecticCocycle_single_self]; decide
      let r : ExtraspecialPlus 2 n := ⟨fun k ↦ if k = i ∨ k = j then 0 else w.vec k, w.z⟩
      have hdisj : ∀ k, p12.vec k = 0 ∨ r.vec k = 0 := fun k ↦ by
        rw [hp12_eq]
        by_cases hki : k = i
        · subst hki; exact Or.inr (by simp [r])
        · by_cases hkj : k = j
          · subst hkj; exact Or.inr (by simp [r])
          · exact Or.inl (by
              change Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) i (1, 1) k +
                Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) j (1, 1) k = 0
              rw [single_ne_zero hki, single_ne_zero hkj, add_zero])
      have hcomm_pr : Commute p12 r := (commute_iff p12 r).mpr (stdSympBilin_disjoint_support hdisj)
      have hpr_eq : p12 * r = w := ExtraspecialPlus.ext
        (funext fun k ↦ by
          rw [mul_vec, hp12_eq]
          change (Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) i (1, 1) k +
              Pi.single (M := fun _ ↦ ZMod 2 × ZMod 2) j (1, 1) k) +
              (if k = i ∨ k = j then 0 else w.vec k) = w.vec k
          by_cases hki : k = i
          · subst hki; simp [single_ne_zero hij ((1 : ZMod 2), (1 : ZMod 2)), h11 k hiS]
          · by_cases hkj : k = j
            · subst hkj; simp [single_ne_zero hki ((1 : ZMod 2), (1 : ZMod 2)), h11 k hjS]
            · rw [single_ne_zero hki, single_ne_zero hkj, add_zero, zero_add,
                ite_eq_right_iff.mpr fun h ↦ h.elim (fun h ↦ absurd h hki)
                  (fun h ↦ absurd h hkj)])
        (by change p12.z + r.z + symplecticCocycle 2 n p12.vec r.vec = w.z
            rw [symplecticCocycle_disjoint_support hdisj, hp12_eq]
            change (0 : ZMod 2) + w.z + 0 = w.z; ring)
      have hr_sq : r ^ 2 = 1 := by
        have h := (hcomm_pr.mul_pow 2).symm.trans (hpr_eq ▸ hw); rwa [hp12_sq, one_mul] at h
      have hr_card : (Finset.univ.filter fun k ↦ r.vec k ≠ 0).card ≤ m := by
        have hsub : (Finset.univ.filter fun k ↦ r.vec k ≠ 0) ⊆ S.erase i := fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r] at hk
          by_cases hki : k = i
          · simp [hki] at hk
          · by_cases hkj : k = j
            · simp [hkj] at hk
            · exact Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
                simpa [hki, hkj] using hk⟩⟩
        have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hiS); omega
      rw [show CommutingTorsionPi1.of (d := 2) w hw =
          CommutingTorsionPi1.of p12 hp12_sq * CommutingTorsionPi1.of r hr_sq by
        rw [CommutingTorsionPi1.of_mul_of_commute hp12_sq hr_sq hcomm_pr]
        congr 1; exact hpr_eq.symm]
      exact mul_mem hp12_H (ih r hr_sq hr_card)

/-- For all $n \ge 2$, `CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) ≃* ExtraspecialPlus 2 n` via
`CommutingTorsionPi1.toGroup`. -/
noncomputable def commutingTorsionPi1TwoMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) ≃* ExtraspecialPlus 2 n := by
  let Z := CommutingTorsionPi1.of (d := 2) (centralGen 2 n) (centralGen_sq_two n)
  let X : Fin n → CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) :=
    fun i ↦ CommutingTorsionPi1.of (xGen 2 i) (xGen_sq_two i)
  let Y : Fin n → CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) :=
    fun i ↦ CommutingTorsionPi1.of (yGen 2 i) (yGen_sq_two i)
  have hzc : ∀ g : ExtraspecialPlus 2 n, Commute (centralGen 2 n) g := fun g ↦
    (Subgroup.mem_center_iff.mp centralGen_mem_center g).symm
  have hcomm_XY : ∀ i, ∃ a₁ a₂ : ℕ, ⁅X i, Y i⁆⁻¹ = Z ^ a₁ * (1 : _) ^ a₂ := fun i ↦ by
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i :=
      if hi : i.1 = 0 then
        ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
    refine ⟨1, 0, ?_⟩
    rw [mermin_peres_plus_two (d := 2) hji (xGen_sq_two j) (yGen_sq_two j)
      (xGen_sq_two i) (yGen_sq_two i) (centralGen_sq_two n), pow_one, pow_zero, mul_one]
    exact inv_eq_of_mul_eq_one_right (by rw [← sq]; exact CommutingTorsionPi1.of_pow_eq_one _ _)
  have hnf := surjective_normalFormEval (m₁ := 2) (m₂ := 1) (p := 2) (n := n)
    (by decide) (by decide) (by decide) Z 1 X Y
    (CommutingTorsionPi1.of_pow_eq_one _ _) (one_pow 1) (Commute.one_right Z)
    (fun i ↦ CommutingTorsionPi1.commute_of _ _ (hzc _))
    (fun i ↦ CommutingTorsionPi1.commute_of _ _ (hzc _))
    (fun i ↦ Commute.one_left _) (fun i ↦ Commute.one_left _)
    (fun {i j} _ ↦ CommutingTorsionPi1.commute_of _ _ (commute_xGen_xGen i j))
    (fun {i j} _ ↦ CommutingTorsionPi1.commute_of _ _ (commute_yGen_yGen i j))
    (fun {i j} hij ↦ CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne hij))
    (fun i ↦ ⟨0, 0, by simp [X]⟩) (fun i ↦ ⟨0, 0, by simp [Y]⟩) hcomm_XY
    (CommutingTorsionPi1.eq_top_of_forall_of_mem of_mem_planeClosure_two)
  have hsurj : Function.Surjective (CommutingTorsionPi1.toGroup 2 (ExtraspecialPlus 2 n)) := by
    intro g
    obtain ⟨xv, hxv⟩ := exists_planeGen_vec_two
      (CommutingTorsionPi1.toGroup 2 (ExtraspecialPlus 2 n)) ExtraspecialPlus.vec rfl
      (fun _ _ ↦ rfl) X Y (fun k ↦ by simp [X]) (fun k ↦ by simp [Y]) g.vec
    let zv := (CommutingTorsionPi1.toGroup 2 (ExtraspecialPlus 2 n) xv).z
    rcases zmod_two_eq_zero_or_one (g.z - zv) with hdz | hdz
    · exact ⟨xv, ExtraspecialPlus.ext hxv (sub_eq_zero.mp hdz).symm⟩
    · refine ⟨Z * xv, ?_⟩
      rw [map_mul]; simp only [Z, CommutingTorsionPi1.toGroup_of]
      refine ExtraspecialPlus.ext (by simp [mul_vec, centralGen_vec, hxv]) ?_
      change 1 + zv + symplecticCocycle 2 n (centralGen 2 n).vec _ = g.z
      rw [centralGen_vec, symplecticCocycle_zero_left, add_zero]; linear_combination -hdz
  have hcard : 2 * 1 * 2 ^ (2 * n) ≤ Fintype.card (ExtraspecialPlus 2 n) := by
    have hc := natCard_eq (p := 2) (n := n)
    rw [Nat.card_eq_fintype_card] at hc; rw [hc, pow_succ', mul_one]
  exact mulEquivOfSurjectiveAndNormalForm _ hsurj _ hnf hcard

/-- Simplicial bridge for `ExtraspecialPlus 2 n` ($n \ge 2$). -/
noncomputable def commutativeFundamentalGroupTwoMulEquiv {n : ℕ} (hn : 2 ≤ n) :
    SSet.commutativeFundamentalGroup 2 (ExtraspecialPlus 2 n) ≃* ExtraspecialPlus 2 n :=
  (CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup 2 _).symm.trans
    (commutingTorsionPi1TwoMulEquiv hn)

/-- For $n \ge 2$, `CommutingTorsionPi1 2 (ExtraspecialPlus 2 n)` is NOT isomorphic to
`twistedDiagSubgroup (ExtraspecialPlus 2 n)` ($2^{2n+1} \neq 2^{2n+2}$). -/
theorem not_nonempty_commutingTorsionPi1Two_mulEquiv_twistedDiag {n : ℕ} (hn : 2 ≤ n) :
    ¬ Nonempty (CommutingTorsionPi1 2 (ExtraspecialPlus 2 n) ≃*
      twistedDiagSubgroup (ExtraspecialPlus 2 n)) := by
  rintro ⟨e⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : Nat.card (ExtraspecialPlus 2 n) =
      Nat.card (twistedDiagSubgroup (ExtraspecialPlus 2 n)) :=
    Nat.card_congr ((commutingTorsionPi1TwoMulEquiv hn).symm.trans e).toEquiv
  rw [natCard_eq, natCard_twistedDiagSubgroup_extraspecialPlus (by omega)] at h1
  have hpos : 0 < 2 ^ (2 * n + 1) := Nat.pos_of_ne_zero (by positivity)
  have h2 : 2 ^ (2 * n + 2) = 2 * 2 ^ (2 * n + 1) := by ring
  omega

end CharTwo

/-! ### `ExtraspecialPlus p n` for odd prime `p` ($n \ge 2$ and $p = 3, n = 1$ sharpness) -/

section OddPrime

/-- Homomorphism `CommutingTorsionPi1 p (ExtraspecialPlus p n) →* Multiplicative (ZMod p)` induced
by the odd-prime Wigner linear character `wignerChar p n` for all $n$. -/
def wignerCharHom {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (n : ℕ) :
    CommutingTorsionPi1 p (ExtraspecialPlus p n) →* Multiplicative (ZMod p) :=
  CommutingTorsionPi1.lift (fun g _ ↦ Multiplicative.ofAdd (wignerChar p n g))
    (by simp) (fun g h _ _ hc ↦ by rw [wignerChar_mul_of_commute hp2 hc, ofAdd_add])

@[simp] theorem wignerCharHom_of {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (g : ExtraspecialPlus p n) (hg : g ^ p = 1) :
    wignerCharHom hp2 n (CommutingTorsionPi1.of g hg) =
      Multiplicative.ofAdd (wignerChar p n g) :=
  CommutingTorsionPi1.lift_of _ _ _ g hg

/-- Simplicial map `N(ℤ_p, E_n^+(p)) ⟶ N(ℤ_p, Multiplicative (ZMod p))` induced by the odd-prime
Wigner linear character `wignerChar p n` (a morphism in $\mathrm{Grp}_{(p)}$ sending
`centralGen p n ↦ 1`) for all $n \ge 0$. -/
def wignerCharNerveHom {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (n : ℕ) :
    SSet.commutativeNerve p (ExtraspecialPlus p n) ⟶
      SSet.commutativeNerve p (Multiplicative (ZMod p)) :=
  SSet.commutativeNerve.mapOfTorsion (fun g ↦ Multiplicative.ofAdd (wignerChar p n g))
    (by simp)
    (fun g _ ↦ by
      rw [← ofAdd_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, ofAdd_zero])
    (fun x y _ _ hc ↦ by rw [wignerChar_mul_of_commute hp2 hc, ofAdd_add])
    (fun _ _ _ _ _ ↦ Commute.all _ _)

@[simp] theorem wignerCharNerveHom_app_coords {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (n : ℕ)
    (k : Opposite SimplexCategory)
    (x : (SSet.commutativeNerve p (ExtraspecialPlus p n)).obj k) (i : Fin k.unop.len) :
    ((wignerCharNerveHom hp2 n).app k x).coords i =
      Multiplicative.ofAdd (wignerChar p n (x.coords i)) := rfl

/-- Homomorphism
`SSet.commutativeFundamentalGroup p (ExtraspecialPlus p n) →* Multiplicative (ZMod p)` induced by
`wignerChar p n`, sending the central edge `centralGen p n` to `1 : ZMod p`. -/
def wignerCharFundamentalGroupHom {p : ℕ} [Fact p.Prime] (hp2 : 2 < p) (n : ℕ) :
    SSet.commutativeFundamentalGroup p (ExtraspecialPlus p n) →* Multiplicative (ZMod p) :=
  (wignerCharHom hp2 n).comp
    (CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup p
      (ExtraspecialPlus p n)).symm.toMonoidHom

@[simp] theorem wignerCharFundamentalGroupHom_of {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p)
    (e : (SSet.commutativeNerve p (ExtraspecialPlus p n)) _⦋1⦌) :
    wignerCharFundamentalGroupHom hp2 n (SSet.pi1.of e) =
      Multiplicative.ofAdd (wignerChar p n (e.coords 0)) :=
  (congrArg (wignerCharHom hp2 n)
    (CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup_symm_of e)).trans
    (wignerCharHom_of hp2 (e.coords 0) (e.pow_eq_one 0))

lemma of_mem_planeClosure_odd {p n : ℕ} [Fact p.Prime] (hp2 : 2 < p) (hn : 2 ≤ n)
    (g : ExtraspecialPlus p n) (hg : g ^ p = 1) :
    let hp_all := pow_prime_eq_one_of_odd (Fact.out : p.Prime) hp2 (n := n)
    let Z := CommutingTorsionPi1.of (d := p) (centralGen p n) (hp_all _)
    let X : Fin n → CommutingTorsionPi1 p (ExtraspecialPlus p n) :=
      fun i ↦ CommutingTorsionPi1.of (xGen p i) (hp_all _)
    let Y : Fin n → CommutingTorsionPi1 p (ExtraspecialPlus p n) :=
      fun i ↦ CommutingTorsionPi1.of (yGen p i) (hp_all _)
    let C := ⁅X ⟨0, by omega⟩, Y ⟨0, by omega⟩⁆
    CommutingTorsionPi1.of g hg ∈ Subgroup.closure ({Z, C} ∪ Set.range X ∪ Set.range Y) := by
  intro hp_all Z X Y C
  let H := Subgroup.closure ({Z, C} ∪ Set.range X ∪ Set.range Y)
  have hZ_mem : Z ∈ H := Subgroup.subset_closure (Or.inl (Or.inl (Set.mem_insert _ _)))
  have hX_mem : ∀ i, X i ∈ H := fun i ↦ Subgroup.subset_closure (Or.inl (Or.inr ⟨i, rfl⟩))
  have hY_mem : ∀ i, Y i ∈ H := fun i ↦ Subgroup.subset_closure (Or.inr ⟨i, rfl⟩)
  have hXp : ∀ (i : Fin n) (a : ZMod p),
      CommutingTorsionPi1.of (d := p) ⟨Pi.single i (a, 0), 0⟩ (hp_all _) ∈ H := fun i a ↦ by
    have heq : (xGen p i : ExtraspecialPlus p n) ^ a.val = ⟨Pi.single i (a, 0), 0⟩ := by
      rw [pow_eq]; refine ExtraspecialPlus.ext (funext fun k ↦ ?_) (by simp [xGen_vec])
      by_cases hk : k = i <;> [simp [hk, xGen_vec]; simp [xGen_vec, single_ne_zero hk]]
    convert pow_mem (hX_mem i) a.val using 1
    rw [show X i ^ a.val = CommutingTorsionPi1.of ((xGen p i) ^ a.val) _ from
      CommutingTorsionPi1.of_pow _ _ _]; congr 1; exact heq.symm
  have hYp : ∀ (i : Fin n) (b : ZMod p),
      CommutingTorsionPi1.of (d := p) ⟨Pi.single i (0, b), 0⟩ (hp_all _) ∈ H := fun i b ↦ by
    have heq : (yGen p i : ExtraspecialPlus p n) ^ b.val = ⟨Pi.single i (0, b), 0⟩ := by
      rw [pow_eq]; refine ExtraspecialPlus.ext (funext fun k ↦ ?_) (by simp [yGen_vec])
      by_cases hk : k = i <;> [simp [hk, yGen_vec]; simp [yGen_vec, single_ne_zero hk]]
    convert pow_mem (hY_mem i) b.val using 1
    rw [show Y i ^ b.val = CommutingTorsionPi1.of ((yGen p i) ^ b.val) _ from
      CommutingTorsionPi1.of_pow _ _ _]; congr 1; exact heq.symm
  have hZpow : ∀ c : ZMod p, CommutingTorsionPi1.of (d := p) ⟨0, c⟩ (hp_all _) ∈ H := fun c ↦ by
    have heq : (centralGen p n) ^ c.val = ⟨0, c⟩ := by
      rw [pow_eq]; exact ExtraspecialPlus.ext (by simp [centralGen_vec]) (by simp [centralGen_vec])
    convert pow_mem hZ_mem c.val using 1
    rw [show Z ^ c.val = CommutingTorsionPi1.of ((centralGen p n) ^ c.val) _ from
      CommutingTorsionPi1.of_pow _ _ _]; congr 1; exact heq.symm
  have hsingle : ∀ (i : Fin n) (ab : ZMod p × ZMod p),
      CommutingTorsionPi1.of (d := p) ⟨Pi.single i ab, 0⟩ (hp_all _) ∈ H := fun i ⟨r, s⟩ ↦ by
    obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i :=
      if hi : i.1 = 0 then
        ⟨⟨1, by omega⟩, fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega⟩
      else ⟨⟨0, by omega⟩, fun h ↦ hi (congrArg Fin.val h).symm⟩
    let w : ExtraspecialPlus p n := ⟨Pi.single i (r, s), 0⟩
    let t₁ : ExtraspecialPlus p n := ⟨Pi.single j (1, -(r * s)), 0⟩
    let t₂ : ExtraspecialPlus p n := ⟨Pi.single j (-1, r * s), 0⟩
    have hdisj_ij : ∀ (a b : ZMod p × ZMod p) (k : Fin n),
        Pi.single (M := fun _ ↦ ZMod p × ZMod p) i a k = 0 ∨
          Pi.single (M := fun _ ↦ ZMod p × ZMod p) j b k = 0 := fun a b k ↦ by
      by_cases hk : k = i
      · subst hk; exact Or.inr (single_ne_zero hji.symm b)
      · exact Or.inl (single_ne_zero hk a)
    have hwt₁ : Commute w t₁ :=
      (commute_iff w t₁).mpr (stdSympBilin_disjoint_support (hdisj_ij _ _))
    have hwt₂ : Commute w t₂ :=
      (commute_iff w t₂).mpr (stdSympBilin_disjoint_support (hdisj_ij _ _))
    have ht₁₂ : Commute t₁ t₂ := by
      rw [commute_iff, stdSympBilin_def]; simp only [t₁, t₂, symplecticCocycle_single_self]; ring
    have hfac : ∀ (a₂ b₂ : ZMod p), r * s + a₂ * b₂ = 0 →
        CommutingTorsionPi1.of (d := p) (w * ⟨Pi.single j (a₂, b₂), 0⟩) (hp_all _) ∈ H :=
      fun a₂ b₂ hsum ↦ by
        let x₁ : ExtraspecialPlus p n := ⟨Pi.single i (r, 0), 0⟩
        let x₂ : ExtraspecialPlus p n := ⟨Pi.single j (a₂, 0), 0⟩
        let y₁ : ExtraspecialPlus p n := ⟨Pi.single i (0, s), 0⟩
        let y₂ : ExtraspecialPlus p n := ⟨Pi.single j (0, b₂), 0⟩
        have hcx : Commute x₁ x₂ :=
          (commute_iff _ _).mpr (stdSympBilin_disjoint_support (hdisj_ij _ _))
        have hcy : Commute y₁ y₂ :=
          (commute_iff _ _).mpr (stdSympBilin_disjoint_support (hdisj_ij _ _))
        have hcxy : Commute (x₁ * x₂) (y₁ * y₂) := by
          rw [commute_iff, stdSympBilin_def]
          simp only [x₁, x₂, y₁, y₂, mul_vec, symplecticCocycle_add_left,
            symplecticCocycle_add_right, symplecticCocycle_single_ne hji.symm,
            symplecticCocycle_single_ne hji, symplecticCocycle_single_self]
          linear_combination hsum
        have hprod : (x₁ * x₂) * (y₁ * y₂) = w * ⟨Pi.single j (a₂, b₂), 0⟩ := by
          refine ExtraspecialPlus.ext (funext fun k ↦ ?_) ?_
          · simp only [x₁, x₂, y₁, y₂, w, mul_vec, Pi.add_apply]
            by_cases hki : k = i
            · subst hki; simp [single_ne_zero hji.symm]
            · by_cases hkj : k = j <;> [simp [hkj, single_ne_zero hji];
                simp [single_ne_zero hki, single_ne_zero hkj]]
          · simp only [x₁, x₂, y₁, y₂, w, mul_z, mul_vec, symplecticCocycle_add_left,
              symplecticCocycle_add_right, symplecticCocycle_single_ne hji.symm,
              symplecticCocycle_single_ne hji, symplecticCocycle_single_self]
            linear_combination hsum
        have hxH : CommutingTorsionPi1.of (d := p) (x₁ * x₂) (hp_all _) ∈ H := by
          rw [← CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) hcx]
          exact mul_mem (hXp i r) (hXp j a₂)
        have hyH : CommutingTorsionPi1.of (d := p) (y₁ * y₂) (hp_all _) ∈ H := by
          rw [← CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) hcy]
          exact mul_mem (hYp i s) (hYp j b₂)
        convert mul_mem hxH hyH using 1
        rw [CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) hcxy]; congr 1
        exact hprod.symm
    have h1H : CommutingTorsionPi1.of (d := p) w (hp_all _) *
        CommutingTorsionPi1.of t₁ (hp_all _) ∈ H := by
      rw [CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) hwt₁]
      exact hfac 1 (-(r * s)) (by ring)
    have h2H : CommutingTorsionPi1.of (d := p) w (hp_all _) *
        CommutingTorsionPi1.of t₂ (hp_all _) ∈ H := by
      rw [CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) hwt₂]
      exact hfac (-1) (r * s) (by ring)
    have ht12_eq : t₁ * t₂ = ⟨0, r * s⟩ := ExtraspecialPlus.ext
      (funext fun k ↦ by
        by_cases hk : k = j <;> [simp [hk, t₁, t₂]; simp [t₁, t₂, single_ne_zero hk]])
      (by simp [t₁, t₂, symplecticCocycle_single_self])
    have ht12H : CommutingTorsionPi1.of (d := p) t₁ (hp_all _) *
        CommutingTorsionPi1.of t₂ (hp_all _) ∈ H := by
      rw [CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) ht₁₂]
      convert hZpow (r * s) using 1; congr 1
    have hcw2 := CommutingTorsionPi1.commute_of (d := p) (hp_all w) (hp_all t₁) hwt₁
    have hsqH : (CommutingTorsionPi1.of (d := p) w (hp_all _)) ^ 2 ∈ H := by
      have hprodH := mul_mem (mul_mem h1H h2H) (inv_mem ht12H)
      rwa [show ((CommutingTorsionPi1.of (d := p) w (hp_all _) *
            CommutingTorsionPi1.of t₁ (hp_all _)) *
          (CommutingTorsionPi1.of w (hp_all _) * CommutingTorsionPi1.of t₂ (hp_all _))) *
          (CommutingTorsionPi1.of t₁ (hp_all _) * CommutingTorsionPi1.of t₂ (hp_all _))⁻¹ =
        (CommutingTorsionPi1.of w (hp_all _)) ^ 2 by
        rw [sq, mul_assoc (CommutingTorsionPi1.of w _),
          ← mul_assoc (CommutingTorsionPi1.of t₁ _), hcw2.symm.eq]; group] at hprodH
    obtain ⟨k, hk⟩ := (Fact.out : p.Prime).odd_of_ne_two (by omega)
    have hw_pow : ((CommutingTorsionPi1.of (d := p) w (hp_all _)) ^ 2) ^ ((p + 1) / 2) =
        CommutingTorsionPi1.of w (hp_all _) := by
      rw [← pow_mul, show 2 * ((p + 1) / 2) = p + 1 by omega, pow_succ,
        CommutingTorsionPi1.of_pow_eq_one, one_mul]
    rw [← hw_pow]; exact pow_mem hsqH _
  suffices hsupp : ∀ (m : ℕ) (w : ExtraspecialPlus p n),
      (Finset.univ.filter fun k ↦ w.vec k ≠ 0).card ≤ m →
      CommutingTorsionPi1.of (d := p) w (hp_all _) ∈ H from hsupp _ g le_rfl
  intro m; induction m with
  | zero =>
    intro w hcard
    have h0 := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hwv : w.vec = 0 := funext fun k ↦ by
      by_contra hk; exact Finset.notMem_empty k (h0 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)
    convert hZpow w.z using 1; congr 1; exact ExtraspecialPlus.ext hwv rfl
  | succ m ih =>
    intro w hcard
    let S := Finset.univ.filter fun k ↦ w.vec k ≠ 0
    have hScard_le : S.card ≤ m + 1 := hcard
    by_cases hS0 : S.card ≤ m
    · exact ih w hS0
    obtain ⟨i, hiS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    let v : ExtraspecialPlus p n := ⟨Pi.single i (w.vec i), 0⟩
    let r : ExtraspecialPlus p n := ⟨fun k ↦ if k = i then 0 else w.vec k, w.z⟩
    have hdisj : ∀ k, v.vec k = 0 ∨ r.vec k = 0 := fun k ↦ by
      by_cases hk : k = i <;> [exact Or.inr (by simp [r, hk]);
        exact Or.inl (single_ne_zero hk (w.vec i))]
    have hcomm_vr : Commute v r := (commute_iff v r).mpr (stdSympBilin_disjoint_support hdisj)
    have hvr_eq : v * r = w := ExtraspecialPlus.ext
      (funext fun k ↦ by
        change Pi.single (M := fun _ ↦ ZMod p × ZMod p) i (w.vec i) k +
            (if k = i then 0 else w.vec k) = w.vec k
        by_cases hk : k = i <;> [simp [hk];
          rw [single_ne_zero hk (w.vec i), zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hk]])
      (by change (0 : ZMod p) + w.z + symplecticCocycle p n v.vec r.vec = w.z
          rw [symplecticCocycle_disjoint_support hdisj]; ring)
    have hr_card : (Finset.univ.filter fun k ↦ r.vec k ≠ 0).card ≤ m := by
      have hsub : (Finset.univ.filter fun k ↦ r.vec k ≠ 0) ⊆ S.erase i := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, r] at hk
        by_cases hki : k = i <;> [simp [hki] at hk;
          exact Finset.mem_erase.mpr ⟨hki, Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
            simpa [hki] using hk⟩⟩]
      have hlt := (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem hiS); omega
    rw [show CommutingTorsionPi1.of (d := p) w (hp_all _) =
        CommutingTorsionPi1.of v (hp_all _) * CommutingTorsionPi1.of r (hp_all _) by
      rw [CommutingTorsionPi1.of_mul_of_commute (hp_all _) (hp_all _) hcomm_vr]
      congr 1; exact hvr_eq.symm]
    exact mul_mem (hsingle i (w.vec i)) (ih r hr_card)

/-- For an odd prime $p$ and all $n \ge 2$, `CommutingTorsionPi1 p (ExtraspecialPlus p n)` is
canonically isomorphic to `twistedDiagSubgroup (ExtraspecialPlus p n)` via `toTwistedDiag`. -/
noncomputable def commutingTorsionPi1PrimeMulEquiv {p n : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hn : 2 ≤ n) :
    CommutingTorsionPi1 p (ExtraspecialPlus p n) ≃*
      twistedDiagSubgroup (ExtraspecialPlus p n) := by
  have hp_all := pow_prime_eq_one_of_odd (Fact.out : p.Prime) hp2 (n := n)
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  let Z := CommutingTorsionPi1.of (d := p) (centralGen p n) (hp_all _)
  let X : Fin n → CommutingTorsionPi1 p (ExtraspecialPlus p n) :=
    fun i ↦ CommutingTorsionPi1.of (xGen p i) (hp_all _)
  let Y : Fin n → CommutingTorsionPi1 p (ExtraspecialPlus p n) :=
    fun i ↦ CommutingTorsionPi1.of (yGen p i) (hp_all _)
  let C := ⁅X i₀, Y i₀⁆
  have hzc : ∀ g : ExtraspecialPlus p n, Commute (centralGen p n) g := fun g ↦
    (Subgroup.mem_center_iff.mp centralGen_mem_center g).symm
  have hcomm_eq : ∀ {i j : Fin n}, i ≠ j → ⁅X i, Y i⁆ = ⁅X j, Y j⁆ := fun {i j} hij ↦ by
    have hdiag_g : Commute (xGen p i * yGen p j) (xGen p j * yGen p i) := by
      rw [commute_iff, stdSympBilin_def]
      simp only [mul_vec, xGen_vec, yGen_vec, symplecticCocycle_add_left,
        symplecticCocycle_add_right, symplecticCocycle_single_ne hij,
        symplecticCocycle_single_ne hij.symm, symplecticCocycle_single_self]; ring
    apply commutatorElement_eq_of_commute_quad
      (CommutingTorsionPi1.commute_of _ _ (commute_xGen_xGen i j))
      (CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne hij))
      (CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne hij.symm).symm)
      (CommutingTorsionPi1.commute_of _ _ (commute_yGen_yGen i j))
    rw [CommutingTorsionPi1.of_mul_of_commute _ _ (commute_xGen_yGen_of_ne hij),
      CommutingTorsionPi1.of_mul_of_commute _ _ (commute_xGen_yGen_of_ne hij.symm)]
    exact CommutingTorsionPi1.commute_of _ _ hdiag_g
  have hC_all : ∀ i : Fin n, ⁅X i, Y i⁆ = C := fun i ↦ by
    by_cases hi : i = i₀ <;> [exact hi ▸ rfl; exact hcomm_eq hi]
  have hcomm_left : ∀ {a b c : CommutingTorsionPi1 p (ExtraspecialPlus p n)},
      Commute a c → Commute b c → Commute ⁅a, b⁆ c := fun ha hb ↦ by
    rw [commutatorElement_def]; exact ((ha.mul_left hb).mul_left ha.inv_left).mul_left hb.inv_left
  have hCX : ∀ i, Commute C (X i) := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, show C = ⁅X i₁, Y i₁⁆ from (hcomm_eq hi₀₁.symm).symm]
      exact hcomm_left
        (CommutingTorsionPi1.commute_of _ _ (commute_xGen_xGen (p := p) i₁ i₀))
        (CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne (p := p) hi₀₁).symm)
    · exact hcomm_left
        (CommutingTorsionPi1.commute_of _ _ (commute_xGen_xGen (p := p) i₀ i))
        (CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne (p := p) hi).symm)
  have hCY : ∀ i, Commute C (Y i) := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, show C = ⁅X i₁, Y i₁⁆ from (hcomm_eq hi₀₁.symm).symm]
      exact hcomm_left
        (CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne (p := p) hi₀₁.symm))
        (CommutingTorsionPi1.commute_of _ _ (commute_yGen_yGen (p := p) i₁ i₀))
    · exact hcomm_left
        (CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne (p := p) (Ne.symm hi)))
        (CommutingTorsionPi1.commute_of _ _ (commute_yGen_yGen (p := p) i₀ i))
  have hCp : C ^ p = 1 := by
    have h := commutatorElement_pow_left_of_commute (hCX i₀) p
    dsimp [C] at h ⊢; rw [← h, CommutingTorsionPi1.of_pow_eq_one, commutatorElement_def]; group
  have hZC : Commute Z C := (hcomm_left
    (CommutingTorsionPi1.commute_of (d := p) _ _ (hzc _)).symm
    (CommutingTorsionPi1.commute_of (d := p) _ _ (hzc _)).symm).symm
  have hcomm_XY : ∀ i, ∃ a₁ a₂ : ℕ, ⁅X i, Y i⁆⁻¹ = Z ^ a₁ * C ^ a₂ := fun i ↦ by
    refine ⟨0, p - 1, ?_⟩; rw [hC_all i, pow_zero, one_mul]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ', Nat.sub_add_cancel (by omega), hCp])
  have hnf := surjective_normalFormEval (m₁ := p) (m₂ := p) (p := p) (n := n)
    (by omega) (by omega) (by omega) Z C X Y
    (CommutingTorsionPi1.of_pow_eq_one _ _) hCp hZC
    (fun i ↦ CommutingTorsionPi1.commute_of _ _ (hzc _))
    (fun i ↦ CommutingTorsionPi1.commute_of _ _ (hzc _)) hCX hCY
    (fun {i j} _ ↦ CommutingTorsionPi1.commute_of _ _ (commute_xGen_xGen i j))
    (fun {i j} _ ↦ CommutingTorsionPi1.commute_of _ _ (commute_yGen_yGen i j))
    (fun {i j} hij ↦ CommutingTorsionPi1.commute_of _ _ (commute_xGen_yGen_of_ne hij))
    (fun i ↦ ⟨0, 0, by simp [X]⟩) (fun i ↦ ⟨0, 0, by simp [Y]⟩) hcomm_XY
    (CommutingTorsionPi1.eq_top_of_forall_of_mem (of_mem_planeClosure_odd hp2 hn))
  have hsurj : Function.Surjective
      (CommutingTorsionPi1.toTwistedDiag p (ExtraspecialPlus p n)) := by
    rintro ⟨⟨g₁, g₂⟩, hmem⟩
    have hE := isExtraspecialPGroup_iff.mp (isExtraspecialPGroup (p := p) (by omega : 1 ≤ n))
    have hc_z : (g₁ * g₂).vec = 0 :=
      (mem_center_iff _).mp (hE.2.2.1 ▸ mem_twistedDiagSubgroup_iff.mp hmem)
    let k := ((2 : ZMod p)⁻¹ * (g₁ * g₂).z).val
    have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 :=
      mul_inv_cancel₀ fun h ↦ by
        have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp h); omega
    let Φ := (twistedDiagSubgroup (ExtraspecialPlus p n)).subtype.comp
      (CommutingTorsionPi1.toTwistedDiag p (ExtraspecialPlus p n))
    have hΦ_of : ∀ (g : ExtraspecialPlus p n) (hg : g ^ p = 1), Φ (CommutingTorsionPi1.of g hg) =
        (g, g⁻¹) := fun g hg ↦ CommutingTorsionPi1.toTwistedDiag_of g hg
    have hC_img : Φ C = (centralGen p n, centralGen p n) := by
      have hcomm_xy : ⁅xGen p i₀, yGen p i₀⁆ = centralGen p n := by
        rw [commutatorElement_eq]; refine ExtraspecialPlus.ext rfl ?_
        rw [xGen_vec, yGen_vec, stdSympBilin_def, symplecticCocycle_single_self,
          symplecticCocycle_single_self]; simp
      have hcomm_inv : ⁅(xGen p i₀)⁻¹, (yGen p i₀)⁻¹⁆ = centralGen p n := by
        rw [commutatorElement_eq]; refine ExtraspecialPlus.ext rfl ?_
        simp only [inv_vec, xGen_vec, yGen_vec, centralGen_z, stdSympBilin_def,
          symplecticCocycle_neg_left, symplecticCocycle_neg_right, neg_neg,
          symplecticCocycle_single_self]; ring
      change Φ ⁅X i₀, Y i₀⁆ = _
      rw [map_commutatorElement, hΦ_of, hΦ_of]; exact Prod.ext hcomm_xy hcomm_inv
    have hZC_img : Φ ((Z⁻¹ * C) ^ k) = (1, g₁ * g₂) := by
      have hbase : Φ (Z⁻¹ * C) = (1, (centralGen p n) ^ 2) := by
        rw [map_mul, map_inv, hΦ_of, hC_img]; exact Prod.ext (inv_mul_cancel _) (by simp [sq])
      rw [map_pow, hbase, Prod.pow_mk, one_pow, ← pow_mul]
      refine Prod.ext rfl (ExtraspecialPlus.ext ?_ ?_)
      · rw [pow_eq, hc_z]; simp [centralGen_vec]
      · rw [pow_eq]
        simp only [centralGen_vec, centralGen_z, symplecticCocycle_zero_left, mul_zero, add_zero,
          mul_one, Nat.cast_mul, Nat.cast_ofNat]
        dsimp [k]; rw [ZMod.natCast_zmod_val, ← mul_assoc, h2, one_mul]
    refine ⟨CommutingTorsionPi1.of g₁ (hp_all g₁) * (Z⁻¹ * C) ^ k, Subtype.ext ?_⟩
    change Φ (CommutingTorsionPi1.of g₁ (hp_all g₁) * (Z⁻¹ * C) ^ k) = (g₁, g₂)
    rw [map_mul, hΦ_of, hZC_img]; ext : 1 <;> simp
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hD : Fintype.card ((Fin p × Fin p) × (Fin n → Fin p × Fin p)) = p * p * p ^ (2 * n) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
      Finset.card_univ]; ring
  have hQ_card : Nat.card ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) =
      p * p * p ^ (2 * n) := by
    rw [natCard_twistedDiagSubgroup_extraspecialPlus (p := p) (n := n) (by omega)]; ring
  let f_comp := CommutingTorsionPi1.toTwistedDiag p (ExtraspecialPlus p n) ∘
    normalFormEval p p p n Z C X Y
  have hcsurj : Function.Surjective f_comp := hsurj.comp hnf
  have hbij : Function.Bijective f_comp := by
    let eDom := Fintype.equivFin ((Fin p × Fin p) × (Fin n → Fin p × Fin p))
    let eCod := Finite.equivFin ↥(twistedDiagSubgroup (ExtraspecialPlus p n))
    have hN : Fintype.card ((Fin p × Fin p) × (Fin n → Fin p × Fin p)) =
        Nat.card ↥(twistedDiagSubgroup (ExtraspecialPlus p n)) := hD.trans hQ_card.symm
    let gfin : Fin (Nat.card ↥(twistedDiagSubgroup (ExtraspecialPlus p n))) →
        Fin (Nat.card ↥(twistedDiagSubgroup (ExtraspecialPlus p n))) :=
      eCod ∘ f_comp ∘ eDom.symm ∘ Fin.cast hN.symm
    have hgsurj : Function.Surjective gfin :=
      eCod.surjective.comp (hcsurj.comp
        (eDom.symm.surjective.comp (Fin.castOrderIso hN.symm).surjective))
    have hg_bij : Function.Bijective gfin :=
      (Fintype.bijective_iff_surjective_and_card gfin).mpr ⟨hgsurj, rfl⟩
    refine ⟨fun a b hab ↦ ?_, hcsurj⟩
    have := hg_bij.1 (show gfin (Fin.cast hN (eDom a)) = gfin (Fin.cast hN (eDom b)) by
      simp [gfin, hab])
    exact eDom.injective ((Fin.castOrderIso hN).injective this)
  refine MulEquiv.ofBijective (CommutingTorsionPi1.toTwistedDiag p (ExtraspecialPlus p n))
    ⟨fun x y hxy ↦ ?_, hsurj⟩
  obtain ⟨a, rfl⟩ := hnf x; obtain ⟨b, rfl⟩ := hnf y; exact congrArg _ (hbij.1 hxy)

/-- Simplicial bridge for odd prime $p$ and $n \ge 2$. -/
noncomputable def commutativeFundamentalGroupPrimeMulEquiv {p n : ℕ} [Fact p.Prime]
    (hp2 : 2 < p) (hn : 2 ≤ n) :
    SSet.commutativeFundamentalGroup p (ExtraspecialPlus p n) ≃*
      twistedDiagSubgroup (ExtraspecialPlus p n) :=
  (CommutingTorsionPi1.mulEquivCommutativeFundamentalGroup p _).symm.trans
    (commutingTorsionPi1PrimeMulEquiv hp2 hn)

/-- At $p = 3, n = 1$, `CommutingTorsionPi1 3 (ExtraspecialPlus 3 1)` is infinite. -/
theorem infinite_commutingTorsionPi1_three_one :
    Infinite (CommutingTorsionPi1 3 (ExtraspecialPlus 3 1)) := by
  let σ : Equiv.Perm ℤ :=
    { toFun := fun x ↦ if x % 3 = 2 then x - 2 else x + 1
      invFun := fun x ↦ if x % 3 = 0 then x + 2 else x - 1
      left_inv := fun x ↦ by dsimp; omega
      right_inv := fun x ↦ by dsimp; omega }
  let τ : Equiv.Perm ℤ :=
    { toFun := fun x ↦ if (x - 1) % 3 = 2 then x - 2 else x + 1
      invFun := fun x ↦ if (x - 1) % 3 = 0 then x + 2 else x - 1
      left_inv := fun x ↦ by dsimp; omega
      right_inv := fun x ↦ by dsimp; omega }
  have hσ3 : σ ^ 3 = 1 := by ext x; change σ (σ (σ x)) = x; dsimp [σ]; omega
  have hτ3 : τ ^ 3 = 1 := by ext x; change τ (τ (τ x)) = x; dsimp [τ]; omega
  let f : ∀ g : ExtraspecialPlus 3 1, g ^ 3 = 1 → Equiv.Perm ℤ := fun g _ ↦
    if (g.vec 0).2 = 0 then σ ^ (g.vec 0).1.val
    else if (g.vec 0).1 = 0 then τ ^ (g.vec 0).2.val else 1
  have hσ_pow : ∀ a b : ZMod 3, σ ^ a.val * σ ^ b.val = σ ^ (a + b).val := fun a b ↦ by
    rw [← pow_add, ZMod.val_add]; conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) 3]
    rw [pow_add, pow_mul, hσ3, one_pow, one_mul]
  have hτ_pow : ∀ a b : ZMod 3, τ ^ a.val * τ ^ b.val = τ ^ (a + b).val := fun a b ↦ by
    rw [← pow_add, ZMod.val_add]; conv_lhs => rw [← Nat.div_add_mod (a.val + b.val) 3]
    rw [pow_add, pow_mul, hτ3, one_pow, one_mul]
  let ψ : CommutingTorsionPi1 3 (ExtraspecialPlus 3 1) →* Equiv.Perm ℤ :=
    CommutingTorsionPi1.lift f (by simp [f]) fun g h _ _ hc ↦ by
      have hB : (g.vec 0).1 * (h.vec 0).2 - (h.vec 0).1 * (g.vec 0).2 = 0 := by
        simpa [stdSympBilin_def, symplecticCocycle_def] using (commute_iff g h).mp hc
      dsimp only [f, mul_vec, Pi.add_apply, Prod.fst_add, Prod.snd_add]
      have hfin : ∀ (u v : ZMod 3 × ZMod 3), u.1 * v.2 - v.1 * u.2 = 0 →
          (u.2 = 0 ∧ v.2 = 0) ∨ (u = 0) ∨ (v = 0) ∨
          (u.2 ≠ 0 ∧ v.2 ≠ 0 ∧ u.1 = 0 ∧ v.1 = 0) ∨
          (u.1 ≠ 0 ∧ u.2 ≠ 0 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ (u.1 + v.1 = 0 ↔ u.2 + v.2 = 0)) := by decide
      rcases hfin (g.vec 0) (h.vec 0) hB with ⟨hg2, hh2⟩ | hg0 | hh0 |
          ⟨hg2, hh2, hg1, hh1⟩ | ⟨hg1, hg2, hh1, hh2, hsum⟩
      · simp [hg2, hh2, hσ_pow]
      · simp [congrArg Prod.fst hg0, congrArg Prod.snd hg0]
      · simp [congrArg Prod.fst hh0, congrArg Prod.snd hh0]
      · by_cases hs2 : (g.vec 0).2 + (h.vec 0).2 = 0 <;> simp [hg2, hh2, hg1, hh1, hτ_pow, hs2]
      · by_cases hs2 : (g.vec 0).2 + (h.vec 0).2 = 0
        · simp [hg1, hg2, hh1, hh2, hsum.mpr hs2, hs2]
        · simp [hg1, hg2, hh1, hh2, show (g.vec 0).1 + (h.vec 0).1 ≠ 0 from
            fun h0 ↦ hs2 (hsum.mp h0), hs2]
  have hp_all := pow_prime_eq_one_of_odd (by decide : Nat.Prime 3) (by decide) (n := 1)
  let γ := CommutingTorsionPi1.of (d := 3) (yGen 3 0 ^ 2) (hp_all _) *
    CommutingTorsionPi1.of (xGen 3 0) (hp_all _)
  have hstep : ∀ z : ℤ, z % 3 = 0 → (ψ γ) z = z + 3 := fun z hz ↦ by
    have hψγ : ψ γ = τ ^ 2 * σ := by
      have hy2 : (yGen 3 (0 : Fin 1)) ^ 2 = ⟨fun _ ↦ (0, 2), 0⟩ := by
        rw [pow_eq]; exact ExtraspecialPlus.ext
          (funext fun i ↦ by rw [Fin.eq_zero i]; simp [yGen_vec])
          (by simp [yGen_vec, symplecticCocycle_def])
      have hf1 : f (yGen 3 0 ^ 2) (hp_all _) = τ ^ 2 := by
        rw [hy2]; dsimp [f]
        simp [show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3).val = 2 by decide]
      have hf2 : f (xGen 3 0) (hp_all _) = σ := by
        simp [f, show (1 : ZMod 3).val = 1 by decide]
      rw [map_mul, CommutingTorsionPi1.lift_of, CommutingTorsionPi1.lift_of, hf1, hf2]
    rw [hψγ]; change τ (τ (σ z)) = z + 3; dsimp [τ, σ]; omega
  have hiter : ∀ k : ℕ, ((ψ γ) ^ k) 0 = (3 * k : ℤ) := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, hstep (3 * k) (by omega)]; push_cast; ring
  exact Infinite.of_injective (fun k : ℕ ↦ γ ^ k) fun a b hab ↦ by
    have := congrArg (fun x ↦ (ψ x) 0) hab; simp only [map_pow, hiter] at this; omega

/-- At $p = 3, n = 1$, `CommutingTorsionPi1 3 (ExtraspecialPlus 3 1)` is NOT isomorphic to the
finite group `twistedDiagSubgroup (ExtraspecialPlus 3 1)`. -/
theorem not_nonempty_commutingTorsionPi1_mulEquiv_twistedDiag_three_one :
    ¬ Nonempty (CommutingTorsionPi1 3 (ExtraspecialPlus 3 1) ≃*
      twistedDiagSubgroup (ExtraspecialPlus 3 1)) := by
  rintro ⟨e⟩
  have := infinite_commutingTorsionPi1_three_one
  have := Finite.of_equiv _ e.symm.toEquiv
  exact not_finite (CommutingTorsionPi1 3 (ExtraspecialPlus 3 1))

end OddPrime

end ExtraspecialPlus

end
