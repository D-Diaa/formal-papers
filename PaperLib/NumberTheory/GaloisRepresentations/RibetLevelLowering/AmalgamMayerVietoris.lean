module

public import Mathlib.GroupTheory.PushoutI
public import Mathlib.LinearAlgebra.Prod
public import PaperLib.NumberTheory.GaloisRepresentations.RibetLevelLowering.CrossedGroupCocycle

/-!
# Amalgamated Group Cohomology and Mayer–Vietoris Gluing

Universal crossed `1`-cocycle gluing on amalgamated group pushouts `Δ = G₁ *_{G₀} G₂`
(`Monoid.PushoutI`), the complete six-term Mayer–Vietoris exact sequence in group cohomology,
two-degeneracy difference and signed-sum kernel isomorphisms, the abstract Ihara
vanishing-to-injectivity criterion, and unconditional producers and sharpness counterexamples on
`ℤ * ℤ`, `ℤ *_ℤ ℤ`, and `(ZMod 2) * (ZMod 2)` with sign action on `ℤ`, following J.-P. Serre,
*Trees* (1980), Chapter II, §1.4, K. A. Ribet, *Invent. Math.* **100** (1990), 431–476, and
F. Diamond & R. Taylor, *Invent. Math.* **115** (1994), 435–462.

## Main declarations

- `liftPushoutLinearAut`, `smul_phi_eq_base_smul`, `glueCocyclePushoutI`,
  `existsUnique_crossedCocycle_pushoutI`: lifting compatible linear group actions and gluing
  compatible crossed `1`-cocycles on `Monoid.PushoutI`.
- `invariantSubmodule_pushoutI_eq`, `connectingMap`, `amalgamResPair`, `twoDegeneracyDiff`,
  `twoDegeneracySum`: maps and `H⁰` intersection of the amalgamated Mayer–Vietoris exact sequence.
- `mem_ker_connectingMap_iff`, `ker_amalgamResPair_eq_range_connectingMap`,
  `ker_twoDegeneracyDiff_eq_range_amalgamResPair`, `kerTwoDegeneracySumEquivAmalgamH1`,
  `twoDegeneracySum_injective_iff`: Mayer–Vietoris exactness, amalgam cohomology kernel
  isomorphisms, and abstract Ihara criterion.
- `firstCohomologyFreeTwoZModEquiv`, `not_injective_twoDegeneracySum_freeTwoZMod`,
  `antiDiag_mem_ker_twoDegeneracySum_diagInt`,
  `dihedralConnectingClass_ne_zero_and_mem_ker_amalgamResPair`: concrete amalgam cohomology
  producers and sharpness counterexamples.

## Source correspondence

- Subsection `\label{subsec:rll-amalgam-mayer-vietoris}` in companion exposition
  `AmalgamMayerVietoris.tex`.
-/

@[expose] public section

namespace NumberTheory.GaloisRepresentations.AmalgamMayerVietoris

open NumberTheory.GaloisRepresentations.CrossedGroupCocycle

/-!
## 1. Action Compatibility and Universal Cocycle Gluing on `Monoid.PushoutI`
-/

section PushoutGluing

variable {R G₀ : Type*} {G : Bool → Type*} {M : Type*}
  [CommRing R] [Group G₀] [∀ b, Group (G b)] [AddCommGroup M] [Module R M]

variable (R M) in
/-- Representation homomorphism `H →* (M ≃ₗ[R] M)` attached to an `R`-linear `H`-action on `M`. -/
def actionToLinearAut (H : Type*) [Group H] [DistribMulAction H M] [SMulCommClass H R M] :
    H →* (M ≃ₗ[R] M) where
  toFun h := DistribMulAction.toLinearEquiv R M h
  map_one' := by
    ext m
    exact one_smul H m
  map_mul' h₁ h₂ := by
    ext m
    exact mul_smul h₁ h₂ m

variable (R M) in
/-- Universal `R`-linear representation `Monoid.PushoutI φ →* (M ≃ₗ[R] M)` lifted from compatible
`G false` and `G true` actions agreeing on `G₀`. -/
noncomputable def liftPushoutLinearAut (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction G₀ M] [SMulCommClass G₀ R M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    (hφ : ∀ (b : Bool) (h : G₀) (m : M), φ b h • m = h • m) :
    Monoid.PushoutI φ →* (M ≃ₗ[R] M) :=
  Monoid.PushoutI.lift
    (fun b ↦ actionToLinearAut R M (G b))
    (actionToLinearAut R M G₀)
    (fun b ↦ by
      ext h m
      exact hφ b h m)

/-- Evaluating `liftPushoutLinearAut` on `Monoid.PushoutI.of b g` recovers `g • m`. -/
@[simp]
theorem liftPushoutLinearAut_of_apply (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction G₀ M] [SMulCommClass G₀ R M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    (hφ : ∀ (b : Bool) (h : G₀) (m : M), φ b h • m = h • m)
    (b : Bool) (g : G b) (m : M) :
    liftPushoutLinearAut R M φ hφ (Monoid.PushoutI.of (φ := φ) b g) m = g • m := by
  rw [liftPushoutLinearAut, Monoid.PushoutI.lift_of]
  rfl

/-- Compatibility of a `PushoutI φ`-module `M` with `Monoid.PushoutI.of` and
`Monoid.PushoutI.base` implies compatibility with each leg `φ b`. -/
theorem smul_phi_eq_base_smul (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction G₀ M] [∀ b, DistribMulAction (G b) M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (b : Bool) (h : G₀) (m : M) :
    φ b h • m = h • m := by
  rw [← h_of b (φ b h) m, Monoid.PushoutI.of_apply_eq_base φ b h, h_base h m]

/-- Two crossed `1`-cocycles on `Monoid.PushoutI φ` are equal iff their restrictions to `G false`
and `G true` coincide. -/
theorem crossedCocycle_pushoutI_ext (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    {Z₁ Z₂ : CrossedCocycle R (Monoid.PushoutI φ) M}
    (h_false : ∀ g : G false,
      Z₁ (Monoid.PushoutI.of (φ := φ) false g) = Z₂ (Monoid.PushoutI.of (φ := φ) false g))
    (h_true : ∀ g : G true,
      Z₁ (Monoid.PushoutI.of (φ := φ) true g) = Z₂ (Monoid.PushoutI.of (φ := φ) true g)) :
    Z₁ = Z₂ := by
  ext x
  refine Monoid.PushoutI.induction_on (motive := fun x ↦ Z₁ x = Z₂ x) x ?_ ?_ ?_
  · intro b g
    cases b with
    | false => exact h_false g
    | true => exact h_true g
  · intro h
    rw [← Monoid.PushoutI.of_apply_eq_base φ false h]
    exact h_false (φ false h)
  · intro x y hx hy
    rw [Z₁.map_mul, Z₂.map_mul, hx, hy]

/-- Covariant homomorphism `CocycleSemidirect (G b) M →* CocycleSemidirect (PushoutI φ) M`
induced by `Monoid.PushoutI.of b`. -/
def mapSemidirectOf (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (b : Bool) :
    CocycleSemidirect (G b) M →* CocycleSemidirect (Monoid.PushoutI φ) M where
  toFun x := ⟨x.fst, Monoid.PushoutI.of (φ := φ) b x.snd⟩
  map_one' := by
    ext
    · rfl
    · exact map_one (Monoid.PushoutI.of (φ := φ) b)
  map_mul' x y := by
    ext
    · change x.fst + x.snd • y.fst = x.fst + Monoid.PushoutI.of (φ := φ) b x.snd • y.fst
      rw [h_of b x.snd y.fst]
    · exact map_mul (Monoid.PushoutI.of (φ := φ) b) x.snd y.snd

/-- Branch homomorphisms `G b →* CocycleSemidirect (Monoid.PushoutI φ) M` assembled from `z₁`
on `G false` and `z₂` on `G true`. -/
def branchSplittingPushoutI (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M) :
    (b : Bool) → G b →* CocycleSemidirect (Monoid.PushoutI φ) M
  | false => (mapSemidirectOf φ h_of false).comp (splittingOfCocycle z₁)
  | true => (mapSemidirectOf φ h_of true).comp (splittingOfCocycle z₂)

/-- Universal semidirect splitting `Monoid.PushoutI φ →* CocycleSemidirect (Monoid.PushoutI φ) M`
lifted via `Monoid.PushoutI.lift` from two cocycles agreeing on `G₀`. -/
noncomputable def gluedSplittingPushoutI (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) :
    Monoid.PushoutI φ →* CocycleSemidirect (Monoid.PushoutI φ) M :=
  Monoid.PushoutI.lift
    (branchSplittingPushoutI φ h_of z₁ z₂)
    ((branchSplittingPushoutI φ h_of z₁ z₂ false).comp (φ false))
    (by
      intro b
      cases b with
      | false => rfl
      | true =>
        ext h
        · exact (hz h).symm
        · change Monoid.PushoutI.of (φ := φ) true (φ true h) =
            Monoid.PushoutI.of (φ := φ) false (φ false h)
          rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base])

/-- The lifted homomorphism `gluedSplittingPushoutI` splits `semidirectProj`. -/
theorem semidirectProj_comp_gluedSplittingPushoutI (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) :
    (semidirectProj (Monoid.PushoutI φ) M).comp
      (gluedSplittingPushoutI φ h_of z₁ z₂ hz) = MonoidHom.id (Monoid.PushoutI φ) := by
  apply Monoid.PushoutI.hom_ext_nonempty
  intro b
  ext g
  cases b with
  | false =>
    change (gluedSplittingPushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of false g)).snd =
      Monoid.PushoutI.of false g
    rw [gluedSplittingPushoutI, Monoid.PushoutI.lift_of]
    rfl
  | true =>
    change (gluedSplittingPushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of true g)).snd =
      Monoid.PushoutI.of true g
    rw [gluedSplittingPushoutI, Monoid.PushoutI.lift_of]
    rfl

/-- Pointwise cocycle gluing on `Monoid.PushoutI φ`: any crossed `1`-cocycles `z₁` on `G false`
and `z₂` on `G true` agreeing on `G₀` glue via semidirect-product splittings to a crossed
`1`-cocycle on `Monoid.PushoutI φ`. -/
noncomputable def glueCocyclePushoutI (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) :
    CrossedCocycle R (Monoid.PushoutI φ) M :=
  cocycleOfSplitting R
    (gluedSplittingPushoutI φ h_of z₁ z₂ hz)
    (semidirectProj_comp_gluedSplittingPushoutI φ h_of z₁ z₂ hz)

/-- Glued cocycle `glueCocyclePushoutI` evaluates to `z₁ g` on `Monoid.PushoutI.of false g`. -/
@[simp]
theorem glueCocyclePushoutI_of_false (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) (g : G false) :
    glueCocyclePushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of (φ := φ) false g) = z₁ g := by
  change (gluedSplittingPushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of false g)).fst = z₁ g
  rw [gluedSplittingPushoutI, Monoid.PushoutI.lift_of]
  rfl

/-- Glued cocycle `glueCocyclePushoutI` evaluates to `z₂ g` on `Monoid.PushoutI.of true g`. -/
@[simp]
theorem glueCocyclePushoutI_of_true (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) (g : G true) :
    glueCocyclePushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of (φ := φ) true g) = z₂ g := by
  change (gluedSplittingPushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of true g)).fst = z₂ g
  rw [gluedSplittingPushoutI, Monoid.PushoutI.lift_of]
  rfl

/-- Glued cocycle `glueCocyclePushoutI` evaluates to `z₁ (φ false h)` on `Monoid.PushoutI.base`. -/
@[simp]
theorem glueCocyclePushoutI_base (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) (h : G₀) :
    glueCocyclePushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.base φ h) = z₁ (φ false h) := by
  rw [← Monoid.PushoutI.of_apply_eq_base φ false h, glueCocyclePushoutI_of_false]

/-- Restricting `glueCocyclePushoutI` to `G false` recovers `z₁`. -/
theorem resCocycle_glueCocyclePushoutI_false (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) :
    resCocycle R (Monoid.PushoutI.of (φ := φ) false) (h_of false)
      (glueCocyclePushoutI φ h_of z₁ z₂ hz) = z₁ := by
  ext g
  exact glueCocyclePushoutI_of_false φ h_of z₁ z₂ hz g

/-- Restricting `glueCocyclePushoutI` to `G true` recovers `z₂`. -/
theorem resCocycle_glueCocyclePushoutI_true (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) :
    resCocycle R (Monoid.PushoutI.of (φ := φ) true) (h_of true)
      (glueCocyclePushoutI φ h_of z₁ z₂ hz) = z₂ := by
  ext g
  exact glueCocyclePushoutI_of_true φ h_of z₁ z₂ hz g

/-- Universal uniqueness of `glueCocyclePushoutI` on `Monoid.PushoutI φ`. -/
theorem existsUnique_crossedCocycle_pushoutI (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (z₁ : CrossedCocycle R (G false) M) (z₂ : CrossedCocycle R (G true) M)
    (hz : ∀ h : G₀, z₁ (φ false h) = z₂ (φ true h)) :
    ∃! Z : CrossedCocycle R (Monoid.PushoutI φ) M,
      resCocycle R (Monoid.PushoutI.of (φ := φ) false) (h_of false) Z = z₁ ∧
        resCocycle R (Monoid.PushoutI.of (φ := φ) true) (h_of true) Z = z₂ := by
  refine ⟨glueCocyclePushoutI φ h_of z₁ z₂ hz,
    ⟨resCocycle_glueCocyclePushoutI_false φ h_of z₁ z₂ hz,
      resCocycle_glueCocyclePushoutI_true φ h_of z₁ z₂ hz⟩, ?_⟩
  rintro Z ⟨hZ₁, hZ₂⟩
  apply crossedCocycle_pushoutI_ext φ
  · intro g
    calc
      Z (Monoid.PushoutI.of false g)
          = resCocycle R (Monoid.PushoutI.of (φ := φ) false) (h_of false) Z g := rfl
      _ = z₁ g := by rw [hZ₁]
      _ = glueCocyclePushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of false g) :=
          (glueCocyclePushoutI_of_false φ h_of z₁ z₂ hz g).symm
  · intro g
    calc
      Z (Monoid.PushoutI.of true g)
          = resCocycle R (Monoid.PushoutI.of (φ := φ) true) (h_of true) Z g := rfl
      _ = z₂ g := by rw [hZ₂]
      _ = glueCocyclePushoutI φ h_of z₁ z₂ hz (Monoid.PushoutI.of true g) :=
          (glueCocyclePushoutI_of_true φ h_of z₁ z₂ hz g).symm

end PushoutGluing

/-!
## 2. Complete Six-Term Mayer–Vietoris Exact Sequence and Abstract Ihara Criterion
-/

section MayerVietoris

/-- Involution `(a, b) ↦ (a, -b)` as an `R`-linear equivalence on `A × B`. -/
def prodSignFlipEquiv (R A B : Type*) [CommRing R] [AddCommGroup A] [AddCommGroup B]
    [Module R A] [Module R B] : (A × B) ≃ₗ[R] (A × B) where
  toFun p := (p.1, -p.2)
  invFun p := (p.1, -p.2)
  left_inv p := Prod.ext rfl (neg_neg p.2)
  right_inv p := Prod.ext rfl (neg_neg p.2)
  map_add' p q := Prod.ext rfl (neg_add p.2 q.2)
  map_smul' r p := Prod.ext rfl (smul_neg r p.2).symm

variable {R G₀ : Type*} {G : Bool → Type*} {M : Type*}
  [CommRing R] [Group G₀] [∀ b, Group (G b)] [AddCommGroup M] [Module R M]

/-- Each factor's invariant submodule `M^{G b}` is contained in `M^{G₀}`. -/
theorem invariantSubmodule_le_base (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction G₀ M] [SMulCommClass G₀ R M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) (b : Bool) :
    invariantSubmodule R (G b) M ≤ invariantSubmodule R G₀ M := by
  intro m hm h
  rw [← smul_phi_eq_base_smul φ h_of h_base b h m]
  exact hm (φ b h)

/-- The sum `M^{G false} ⊔ M^{G true}` of factor invariants is always contained in `M^{G₀}`. -/
theorem invariantSubmodule_sup_le_base (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction G₀ M] [SMulCommClass G₀ R M]
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M ≤
      invariantSubmodule R G₀ M :=
  sup_le
    (invariantSubmodule_le_base φ h_of h_base false)
    (invariantSubmodule_le_base φ h_of h_base true)

/-- Zeroth cohomology exactness on `Monoid.PushoutI φ`: `M^Δ = M^{G false} ⊓ M^{G true}`. -/
theorem invariantSubmodule_pushoutI_eq (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m) :
    invariantSubmodule R (Monoid.PushoutI φ) M =
      invariantSubmodule R (G false) M ⊓ invariantSubmodule R (G true) M := by
  ext m
  rw [mem_invariantSubmodule_iff, Submodule.mem_inf,
    mem_invariantSubmodule_iff, mem_invariantSubmodule_iff]
  constructor
  · intro hm
    exact ⟨fun g ↦ (h_of false g m).symm.trans (hm _), fun g ↦ (h_of true g m).symm.trans (hm _)⟩
  · rintro ⟨hm₁, hm₂⟩ x
    refine Monoid.PushoutI.induction_on (motive := fun x ↦ x • m = m) x ?_ ?_ ?_
    · intro b g
      cases b with
      | false => exact (h_of false g m).trans (hm₁ g)
      | true => exact (h_of true g m).trans (hm₂ g)
    · intro h
      rw [← Monoid.PushoutI.of_apply_eq_base φ false h, h_of false]
      exact hm₁ (φ false h)
    · intro x y hx hy
      rw [mul_smul, hy, hx]

variable (R) in
/-- Amalgam restriction pair `H¹(Δ, M) →ₗ[R] H¹(G false, M) × H¹(G true, M)`. -/
def amalgamResPair (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m) :
    FirstCohomology R (Monoid.PushoutI φ) M →ₗ[R]
      FirstCohomology R (G false) M × FirstCohomology R (G true) M :=
  LinearMap.prod
    (resH1 R (Monoid.PushoutI.of (φ := φ) false) (h_of false))
    (resH1 R (Monoid.PushoutI.of (φ := φ) true) (h_of true))

/-- Pointwise evaluation of `amalgamResPair` into restricted cohomology classes. -/
@[simp]
theorem amalgamResPair_apply (φ : (b : Bool) → G₀ →* G b)
    [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (c : FirstCohomology R (Monoid.PushoutI φ) M) :
    amalgamResPair R φ h_of c =
      (resH1 R (Monoid.PushoutI.of (φ := φ) false) (h_of false) c,
        resH1 R (Monoid.PushoutI.of (φ := φ) true) (h_of true) c) :=
  rfl

section SequenceMaps

variable [DistribMulAction G₀ M] [SMulCommClass G₀ R M]
  [∀ b, DistribMulAction (G b) M] [∀ b, SMulCommClass (G b) R M]

variable (R) in
/-- Two-degeneracy difference map `H¹(G false, M) × H¹(G true, M) →ₗ[R] H¹(G₀, M)` sending
`(c₁, c₂)` to `resH1 (φ false) c₁ - resH1 (φ true) c₂`. -/
def twoDegeneracyDiff (φ : (b : Bool) → G₀ →* G b) [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    (FirstCohomology R (G false) M × FirstCohomology R (G true) M) →ₗ[R]
      FirstCohomology R G₀ M :=
  (resH1 R (φ false) (smul_phi_eq_base_smul φ h_of h_base false)).comp (LinearMap.fst R _ _) -
    (resH1 R (φ true) (smul_phi_eq_base_smul φ h_of h_base true)).comp (LinearMap.snd R _ _)

/-- Evaluation of `twoDegeneracyDiff` at `(c₁, c₂)`. -/
@[simp]
theorem twoDegeneracyDiff_apply (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (p : FirstCohomology R (G false) M × FirstCohomology R (G true) M) :
    twoDegeneracyDiff R φ h_of h_base p =
      resH1 R (φ false) (smul_phi_eq_base_smul φ h_of h_base false) p.1 -
        resH1 R (φ true) (smul_phi_eq_base_smul φ h_of h_base true) p.2 :=
  rfl

variable (R) in
/-- Signed two-degeneracy sum map `H¹(G false, M) × H¹(G true, M) →ₗ[R] H¹(G₀, M)` sending
`(c₁, c₂)` to `resH1 (φ false) c₁ + resH1 (φ true) c₂`. -/
def twoDegeneracySum (φ : (b : Bool) → G₀ →* G b) [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    (FirstCohomology R (G false) M × FirstCohomology R (G true) M) →ₗ[R]
      FirstCohomology R G₀ M :=
  (resH1 R (φ false) (smul_phi_eq_base_smul φ h_of h_base false)).comp (LinearMap.fst R _ _) +
    (resH1 R (φ true) (smul_phi_eq_base_smul φ h_of h_base true)).comp (LinearMap.snd R _ _)

/-- Evaluation of `twoDegeneracySum` at `(c₁, c₂)`. -/
@[simp]
theorem twoDegeneracySum_apply (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (p : FirstCohomology R (G false) M × FirstCohomology R (G true) M) :
    twoDegeneracySum R φ h_of h_base p =
      resH1 R (φ false) (smul_phi_eq_base_smul φ h_of h_base false) p.1 +
        resH1 R (φ true) (smul_phi_eq_base_smul φ h_of h_base true) p.2 :=
  rfl

variable (R) in
/-- Canonical `R`-linear isomorphism `ker(twoDegeneracySum) ≃ₗ[R] ker(twoDegeneracyDiff)` via
`(c₁, c₂) ↦ (c₁, -c₂)`. -/
def kerTwoDegeneracySumEquivDiff (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    LinearMap.ker (twoDegeneracySum R φ h_of h_base) ≃ₗ[R]
      LinearMap.ker (twoDegeneracyDiff R φ h_of h_base) where
  toFun x := ⟨(x.1.1, -x.1.2), by
    rw [LinearMap.mem_ker, twoDegeneracyDiff_apply, map_neg, sub_neg_eq_add]
    exact x.2⟩
  invFun y := ⟨(y.1.1, -y.1.2), by
    rw [LinearMap.mem_ker, twoDegeneracySum_apply, map_neg, ← sub_eq_add_neg]
    exact y.2⟩
  left_inv x := Subtype.ext (Prod.ext rfl (neg_neg x.1.2))
  right_inv y := Subtype.ext (Prod.ext rfl (neg_neg y.1.2))
  map_add' x y := Subtype.ext (Prod.ext rfl (neg_add x.1.2 y.1.2))
  map_smul' r x := Subtype.ext (Prod.ext rfl (smul_neg r x.1.2).symm)

variable (R) in
/-- Connecting crossed `1`-cocycle on `Monoid.PushoutI φ` attached to `m₀ ∈ M^{G₀}`, obtained by
gluing `coboundaryMap m₀` on `G false` with `0` on `G true`. -/
noncomputable def connectingCocycle (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (m₀ : invariantSubmodule R G₀ M) :
    CrossedCocycle R (Monoid.PushoutI φ) M :=
  glueCocyclePushoutI φ h_of (coboundaryMap R (G false) M m₀.1) 0
    (fun h ↦ by
      rw [coboundaryMap_apply, smul_phi_eq_base_smul φ h_of h_base false h m₀.1,
        m₀.2 h, sub_self, CrossedCocycle.zero_apply])

/-- Evaluating `connectingCocycle` on `Monoid.PushoutI.of false g` gives `g • m₀ - m₀`. -/
@[simp]
theorem connectingCocycle_of_false (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (m₀ : invariantSubmodule R G₀ M) (g : G false) :
    connectingCocycle R φ h_of h_base m₀ (Monoid.PushoutI.of (φ := φ) false g) =
      g • (m₀ : M) - (m₀ : M) :=
  glueCocyclePushoutI_of_false φ h_of _ _ _ g

/-- Evaluating `connectingCocycle` on `Monoid.PushoutI.of true g` gives `0`. -/
@[simp]
theorem connectingCocycle_of_true (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (m₀ : invariantSubmodule R G₀ M) (g : G true) :
    connectingCocycle R φ h_of h_base m₀ (Monoid.PushoutI.of (φ := φ) true g) = 0 :=
  glueCocyclePushoutI_of_true φ h_of _ _ _ g

variable (R) in
/-- Auxiliary `R`-linear lift `M^{G₀} →ₗ[R] CrossedCocycle R (Monoid.PushoutI φ) M`. -/
noncomputable def connectingCocycleLinear (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    invariantSubmodule R G₀ M →ₗ[R] CrossedCocycle R (Monoid.PushoutI φ) M where
  toFun := connectingCocycle R φ h_of h_base
  map_add' a b := by
    apply crossedCocycle_pushoutI_ext φ
    · intro g
      rw [connectingCocycle_of_false, CrossedCocycle.add_apply, connectingCocycle_of_false,
        connectingCocycle_of_false, Submodule.coe_add, smul_add]
      abel
    · intro g
      rw [connectingCocycle_of_true, CrossedCocycle.add_apply, connectingCocycle_of_true,
        connectingCocycle_of_true, add_zero]
  map_smul' r a := by
    apply crossedCocycle_pushoutI_ext φ
    · intro g
      rw [connectingCocycle_of_false, CrossedCocycle.smul_apply, connectingCocycle_of_false,
        Submodule.coe_smul_of_tower, smul_comm g r (a : M), smul_sub]
      rfl
    · intro g
      rw [connectingCocycle_of_true, CrossedCocycle.smul_apply, connectingCocycle_of_true,
        smul_zero]

variable (R) in
/-- Mayer–Vietoris connecting `R`-linear homomorphism `δ : M^{G₀} →ₗ[R] H¹(Δ, M)`. -/
noncomputable def connectingMap (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    invariantSubmodule R G₀ M →ₗ[R] FirstCohomology R (Monoid.PushoutI φ) M :=
  mkH1.comp (connectingCocycleLinear R φ h_of h_base)

/-- Action of `connectingMap` on `m₀ ∈ M^{G₀}` is `mkH1 (connectingCocycle R φ h_of h_base m₀)`. -/
@[simp]
theorem connectingMap_apply (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (m₀ : invariantSubmodule R G₀ M) :
    connectingMap R φ h_of h_base m₀ = mkH1 (connectingCocycle R φ h_of h_base m₀) :=
  rfl

/-- Exactness at `M^{G₀}`: `m₀ ∈ ker(connectingMap)` iff `(m₀ : M) ∈ M^{G false} ⊔ M^{G true}`. -/
theorem mem_ker_connectingMap_iff (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (m₀ : invariantSubmodule R G₀ M) :
    m₀ ∈ LinearMap.ker (connectingMap R φ h_of h_base) ↔
      (m₀ : M) ∈ invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M := by
  rw [LinearMap.mem_ker, connectingMap_apply, mkH1_eq_zero_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hx_true : x ∈ invariantSubmodule R (G true) M := by
      intro g₂
      have hg₂ := congrArg (fun z : CrossedCocycle R (Monoid.PushoutI φ) M ↦
        z (Monoid.PushoutI.of true g₂)) hx
      rw [coboundaryMap_apply, h_of true g₂ x, connectingCocycle_of_true] at hg₂
      exact sub_eq_zero.mp hg₂
    have hx_false : (m₀ : M) - x ∈ invariantSubmodule R (G false) M := by
      intro g₁
      have hg₁ := congrArg (fun z : CrossedCocycle R (Monoid.PushoutI φ) M ↦
        z (Monoid.PushoutI.of false g₁)) hx
      rw [coboundaryMap_apply, h_of false g₁ x, connectingCocycle_of_false] at hg₁
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp hg₁.symm
    have hsum : (m₀ : M) = ((m₀ : M) - x) + x := (sub_add_cancel (m₀ : M) x).symm
    rw [hsum]
    exact Submodule.add_mem_sup hx_false hx_true
  · intro hm
    rcases Submodule.mem_sup.mp hm with ⟨m₁, hm₁, m₂, hm₂, hm₁₂⟩
    refine ⟨m₂, ?_⟩
    apply crossedCocycle_pushoutI_ext φ
    · intro g₁
      rw [coboundaryMap_apply, h_of false g₁ m₂, connectingCocycle_of_false, ← hm₁₂,
        smul_add, hm₁ g₁]
      abel
    · intro g₂
      rw [coboundaryMap_apply, h_of true g₂ m₂, connectingCocycle_of_true, hm₂ g₂, sub_self]

/-- Composition of `amalgamResPair` with `connectingMap` vanishes identically. -/
theorem amalgamResPair_comp_connectingMap (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    (amalgamResPair R φ h_of).comp (connectingMap R φ h_of h_base) = 0 := by
  ext m₀
  · change resH1 R (Monoid.PushoutI.of false) (h_of false)
      (mkH1 (connectingCocycle R φ h_of h_base m₀)) = 0
    rw [resH1_mkH1, connectingCocycle, resCocycle_glueCocyclePushoutI_false, mkH1_coboundaryMap]
  · change resH1 R (Monoid.PushoutI.of true) (h_of true)
      (mkH1 (connectingCocycle R φ h_of h_base m₀)) = 0
    rw [resH1_mkH1, connectingCocycle, resCocycle_glueCocyclePushoutI_true, map_zero]

/-- Exactness at `H¹(Δ, M)`: `ker(amalgamResPair) = range(connectingMap)`. -/
theorem ker_amalgamResPair_eq_range_connectingMap (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    LinearMap.ker (amalgamResPair R φ h_of) =
      LinearMap.range (connectingMap R φ h_of h_base) := by
  apply le_antisymm
  · intro c hc
    rcases mkH1_surjective R (Monoid.PushoutI φ) M c with ⟨Z, rfl⟩
    rw [LinearMap.mem_ker, amalgamResPair_apply, Prod.mk_eq_zero,
      resH1_mkH1, resH1_mkH1, mkH1_eq_zero_iff, mkH1_eq_zero_iff] at hc
    rcases hc with ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩
    have hm₁₂ : m₁ - m₂ ∈ invariantSubmodule R G₀ M := by
      intro h
      have hf := congrArg (fun z : CrossedCocycle R (G false) M ↦ z (φ false h)) hm₁
      have ht := congrArg (fun z : CrossedCocycle R (G true) M ↦ z (φ true h)) hm₂
      rw [coboundaryMap_apply, smul_phi_eq_base_smul φ h_of h_base false h m₁,
        resCocycle_apply, Monoid.PushoutI.of_apply_eq_base] at hf
      rw [coboundaryMap_apply, smul_phi_eq_base_smul φ h_of h_base true h m₂,
        resCocycle_apply, Monoid.PushoutI.of_apply_eq_base] at ht
      rw [smul_sub]
      exact sub_eq_sub_iff_sub_eq_sub.mp (hf.trans ht.symm)
    refine ⟨⟨m₁ - m₂, hm₁₂⟩, ?_⟩
    rw [connectingMap_apply, eq_comm, mkH1_eq_iff]
    refine ⟨m₂, ?_⟩
    apply crossedCocycle_pushoutI_ext φ
    · intro g₁
      have hg₁ := congrArg (fun z : CrossedCocycle R (G false) M ↦ z g₁) hm₁
      rw [coboundaryMap_apply, resCocycle_apply] at hg₁
      rw [coboundaryMap_apply, h_of false g₁ m₂, CrossedCocycle.sub_apply, ← hg₁,
        connectingCocycle_of_false, Submodule.coe_mk, smul_sub]
      abel
    · intro g₂
      have hg₂ := congrArg (fun z : CrossedCocycle R (G true) M ↦ z g₂) hm₂
      rw [coboundaryMap_apply, resCocycle_apply] at hg₂
      rw [coboundaryMap_apply, h_of true g₂ m₂, CrossedCocycle.sub_apply, ← hg₂,
        connectingCocycle_of_true, sub_zero]
  · rintro _ ⟨m₀, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
      amalgamResPair_comp_connectingMap φ h_of h_base]
    rfl

/-- Cocycle-level characterization of `ker(amalgamResPair)` via `m₁ - m₂ ∈ M^{G₀}`. -/
theorem mkH1_mem_ker_amalgamResPair_iff (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (Z : CrossedCocycle R (Monoid.PushoutI φ) M) :
    mkH1 Z ∈ LinearMap.ker (amalgamResPair R φ h_of) ↔
      ∃ m₁ m₂ : M, (∀ h : G₀, h • (m₁ - m₂) = m₁ - m₂) ∧
        (∀ g₁ : G false, Z (Monoid.PushoutI.of false g₁) = g₁ • m₁ - m₁) ∧
        (∀ g₂ : G true, Z (Monoid.PushoutI.of true g₂) = g₂ • m₂ - m₂) := by
  constructor
  · intro hZ
    rw [ker_amalgamResPair_eq_range_connectingMap φ h_of h_base] at hZ
    rcases hZ with ⟨m₀, hm₀⟩
    rw [connectingMap_apply, eq_comm, mkH1_eq_iff] at hm₀
    rcases hm₀ with ⟨x, hx⟩
    refine ⟨(m₀ : M) + x, x, fun h ↦ ?_, ?_, ?_⟩
    · rw [add_sub_cancel_right]
      exact m₀.2 h
    · intro g₁
      have hg₁ := congrArg (fun z : CrossedCocycle R (Monoid.PushoutI φ) M ↦
        z (Monoid.PushoutI.of false g₁)) hx
      rw [coboundaryMap_apply, h_of false g₁ x, CrossedCocycle.sub_apply,
        connectingCocycle_of_false] at hg₁
      rw [smul_add, sub_eq_iff_eq_add.mp hg₁.symm]
      abel
    · intro g₂
      have hg₂ := congrArg (fun z : CrossedCocycle R (Monoid.PushoutI φ) M ↦
        z (Monoid.PushoutI.of true g₂)) hx
      rw [coboundaryMap_apply, h_of true g₂ x, CrossedCocycle.sub_apply,
        connectingCocycle_of_true, sub_zero] at hg₂
      exact hg₂.symm
  · rintro ⟨m₁, m₂, _, hm₁, hm₂⟩
    rw [LinearMap.mem_ker, amalgamResPair_apply, Prod.mk_eq_zero,
      resH1_mkH1, resH1_mkH1, mkH1_eq_zero_iff, mkH1_eq_zero_iff]
    exact ⟨⟨m₁, CrossedCocycle.ext fun g₁ ↦ (hm₁ g₁).symm⟩,
      ⟨m₂, CrossedCocycle.ext fun g₂ ↦ (hm₂ g₂).symm⟩⟩

/-- Exact criterion for injectivity of `amalgamResPair`: `amalgamResPair` is injective iff
`M^{G₀} = M^{G false} ⊔ M^{G true}`. -/
theorem amalgamResPair_injective_iff (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    Function.Injective (amalgamResPair R φ h_of) ↔
      invariantSubmodule R G₀ M =
        invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M := by
  rw [← LinearMap.ker_eq_bot, ker_amalgamResPair_eq_range_connectingMap φ h_of h_base,
    LinearMap.range_eq_bot, ← LinearMap.ker_eq_top, Submodule.eq_top_iff']
  constructor
  · intro hker
    refine le_antisymm (fun m hm ↦ ?_) (invariantSubmodule_sup_le_base φ h_of h_base)
    exact (mem_ker_connectingMap_iff φ h_of h_base ⟨m, hm⟩).mp (hker ⟨m, hm⟩)
  · intro heq m₀
    rw [mem_ker_connectingMap_iff φ h_of h_base m₀, ← heq]
    exact m₀.2

/-- Whenever `M^{G₀} = M^{G false} ⊔ M^{G true}`, `amalgamResPair` is injective. -/
theorem amalgamResPair_injective_of_sup_invariant_eq (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (h_inv : invariantSubmodule R G₀ M =
      invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M) :
    Function.Injective (amalgamResPair R φ h_of) :=
  (amalgamResPair_injective_iff φ h_of h_base).mpr h_inv

/-- Whenever `Monoid.PushoutI φ` acts trivially on `M`, `amalgamResPair` is injective. -/
theorem amalgamResPair_injective_of_trivial (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (h_triv : ∀ (x : Monoid.PushoutI φ) (m : M), x • m = m) :
    Function.Injective (amalgamResPair R φ h_of) := by
  apply amalgamResPair_injective_of_sup_invariant_eq φ h_of h_base
  have h₀ : invariantSubmodule R G₀ M = ⊤ :=
    invariantSubmodule_eq_top_of_trivial (fun h m ↦ (h_base h m).symm.trans (h_triv _ m))
  have h₁ : invariantSubmodule R (G false) M = ⊤ :=
    invariantSubmodule_eq_top_of_trivial (fun g m ↦ (h_of false g m).symm.trans (h_triv _ m))
  rw [h₀, h₁, top_sup_eq]

/-- Composition of `twoDegeneracyDiff` with `amalgamResPair` vanishes identically. -/
theorem twoDegeneracyDiff_comp_amalgamResPair (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    (twoDegeneracyDiff R φ h_of h_base).comp (amalgamResPair R φ h_of) = 0 := by
  ext c
  rcases mkH1_surjective R (Monoid.PushoutI φ) M c with ⟨Z, rfl⟩
  rw [LinearMap.comp_apply, amalgamResPair_apply, twoDegeneracyDiff_apply,
    resH1_mkH1, resH1_mkH1, resH1_mkH1, resH1_mkH1, LinearMap.zero_apply, sub_eq_zero]
  apply congrArg mkH1
  ext h
  rw [resCocycle_apply, resCocycle_apply, resCocycle_apply, resCocycle_apply,
    Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]

/-- Mayer–Vietoris exactness at `H¹(G false, M) × H¹(G true, M)`:
`ker(twoDegeneracyDiff) = range(amalgamResPair)`. -/
theorem ker_twoDegeneracyDiff_eq_range_amalgamResPair (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m) :
    LinearMap.ker (twoDegeneracyDiff R φ h_of h_base) =
      LinearMap.range (amalgamResPair R φ h_of) := by
  apply le_antisymm
  · rintro ⟨c₁, c₂⟩ hc
    rcases mkH1_surjective R (G false) M c₁ with ⟨z₁, rfl⟩
    rcases mkH1_surjective R (G true) M c₂ with ⟨z₂, rfl⟩
    rw [LinearMap.mem_ker, twoDegeneracyDiff_apply, resH1_mkH1, resH1_mkH1,
      ← map_sub, mkH1_eq_zero_iff] at hc
    rcases hc with ⟨m₀, hm₀⟩
    let z₂' : CrossedCocycle R (G true) M := z₂ + coboundaryMap R (G true) M m₀
    have hz' : ∀ h : G₀, z₁ (φ false h) = z₂' (φ true h) := by
      intro h
      have hh := congrArg (fun z : CrossedCocycle R G₀ M ↦ z h) hm₀
      rw [coboundaryMap_apply, CrossedCocycle.sub_apply, resCocycle_apply,
        resCocycle_apply] at hh
      change z₁ (φ false h) = z₂ (φ true h) + (φ true h • m₀ - m₀)
      rw [smul_phi_eq_base_smul φ h_of h_base true h m₀, hh]
      abel
    refine ⟨mkH1 (glueCocyclePushoutI φ h_of z₁ z₂' hz'), ?_⟩
    rw [amalgamResPair_apply, resH1_mkH1, resH1_mkH1,
      resCocycle_glueCocyclePushoutI_false, resCocycle_glueCocyclePushoutI_true]
    refine Prod.ext rfl ?_
    change mkH1 (z₂ + coboundaryMap R (G true) M m₀) = mkH1 z₂
    rw [map_add, mkH1_coboundaryMap, add_zero]
  · rintro _ ⟨c, rfl⟩
    rw [LinearMap.mem_ker, ← LinearMap.comp_apply,
      twoDegeneracyDiff_comp_amalgamResPair φ h_of h_base]
    rfl

variable (R) in
/-- Canonical `R`-linear isomorphism `ker(twoDegeneracyDiff) ≃ₗ[R] H¹(Δ, M)` when
`M^{G₀} = M^{G false} ⊔ M^{G true}`. -/
noncomputable def kerTwoDegeneracyDiffEquivAmalgamH1 (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (h_inv : invariantSubmodule R G₀ M =
      invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M) :
    LinearMap.ker (twoDegeneracyDiff R φ h_of h_base) ≃ₗ[R]
      FirstCohomology R (Monoid.PushoutI φ) M :=
  (LinearEquiv.ofEq _ _ (ker_twoDegeneracyDiff_eq_range_amalgamResPair φ h_of h_base)).trans
    (LinearEquiv.ofInjective (amalgamResPair R φ h_of)
      (amalgamResPair_injective_of_sup_invariant_eq φ h_of h_base h_inv)).symm

variable (R) in
/-- Canonical `R`-linear isomorphism `ker(twoDegeneracySum) ≃ₗ[R] H¹(Δ, M)` when
`M^{G₀} = M^{G false} ⊔ M^{G true}`. -/
noncomputable def kerTwoDegeneracySumEquivAmalgamH1 (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (h_inv : invariantSubmodule R G₀ M =
      invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M) :
    LinearMap.ker (twoDegeneracySum R φ h_of h_base) ≃ₗ[R]
      FirstCohomology R (Monoid.PushoutI φ) M :=
  (kerTwoDegeneracySumEquivDiff R φ h_of h_base).trans
    (kerTwoDegeneracyDiffEquivAmalgamH1 R φ h_of h_base h_inv)

/-- Abstract Ihara vanishing-to-injectivity criterion: when `M^{G₀} = M^{G false} ⊔ M^{G true}`,
`twoDegeneracySum` is injective if and only if `FirstCohomology R (Monoid.PushoutI φ) M` is
subsingleton (`= 0`). -/
theorem twoDegeneracySum_injective_iff (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (h_inv : invariantSubmodule R G₀ M =
      invariantSubmodule R (G false) M ⊔ invariantSubmodule R (G true) M) :
    Function.Injective (twoDegeneracySum R φ h_of h_base) ↔
      Subsingleton (FirstCohomology R (Monoid.PushoutI φ) M) := by
  rw [← LinearMap.ker_eq_bot,
    ← (kerTwoDegeneracySumEquivAmalgamH1 R φ h_of h_base h_inv).toEquiv.subsingleton_congr]
  constructor
  · intro hbot
    rw [hbot]
    infer_instance
  · intro _
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : LinearMap.ker _) 0)

/-- Trivial-action specialization of the abstract Ihara criterion: when `Monoid.PushoutI φ` acts
trivially on `M`, `twoDegeneracySum` is injective iff `FirstCohomology R (Monoid.PushoutI φ) M`
is subsingleton. -/
theorem twoDegeneracySum_injective_iff_of_trivial (φ : (b : Bool) → G₀ →* G b)
    [DistribMulAction (Monoid.PushoutI φ) M] [SMulCommClass (Monoid.PushoutI φ) R M]
    (h_of : ∀ (b : Bool) (g : G b) (m : M), Monoid.PushoutI.of (φ := φ) b g • m = g • m)
    (h_base : ∀ (h : G₀) (m : M), Monoid.PushoutI.base φ h • m = h • m)
    (h_triv : ∀ (x : Monoid.PushoutI φ) (m : M), x • m = m) :
    Function.Injective (twoDegeneracySum R φ h_of h_base) ↔
      Subsingleton (FirstCohomology R (Monoid.PushoutI φ) M) := by
  have h₀ : invariantSubmodule R G₀ M = ⊤ :=
    invariantSubmodule_eq_top_of_trivial (fun h m ↦ (h_base h m).symm.trans (h_triv _ m))
  have h₁ : invariantSubmodule R (G false) M = ⊤ :=
    invariantSubmodule_eq_top_of_trivial (fun g m ↦ (h_of false g m).symm.trans (h_triv _ m))
  exact twoDegeneracySum_injective_iff φ h_of h_base (by rw [h₀, h₁, top_sup_eq])

end SequenceMaps

end MayerVietoris

/-!
## 3. Concrete Amalgam Producers and Sharpness Counterexamples
-/

section AmalgamCounterexamples

/-- Pushout diagram `(b : Bool) → Unit →* Multiplicative ℤ` presenting the free product `ℤ * ℤ`. -/
def freeTwoPushoutHom : (_b : Bool) → Unit →* Multiplicative ℤ := fun _ ↦ 1

/-- Free product group `FreeTwoAmalgam = (Multiplicative ℤ) *_{Unit} (Multiplicative ℤ)`. -/
abbrev FreeTwoAmalgam : Type := Monoid.PushoutI freeTwoPushoutHom

/-- Explicit `R`-linear isomorphism
`FirstCohomology R FreeTwoAmalgam (TrivialMod M) ≃ₗ[R] M × M`. -/
noncomputable def firstCohomologyFreeTwoEquiv (R M : Type*) [CommRing R]
    [AddCommGroup M] [Module R M] :
    FirstCohomology R FreeTwoAmalgam (TrivialMod M) ≃ₗ[R] M × M := by
  have h_inv : invariantSubmodule R Unit (TrivialMod M) =
      invariantSubmodule R (Multiplicative ℤ) (TrivialMod M) ⊔
        invariantSubmodule R (Multiplicative ℤ) (TrivialMod M) := by
    rw [invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl),
      invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl), top_sup_eq]
  have h_ker : LinearMap.ker (twoDegeneracyDiff R freeTwoPushoutHom
      (M := TrivialMod M) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro p
    exact Subsingleton.elim _ 0
  exact (kerTwoDegeneracyDiffEquivAmalgamH1 R freeTwoPushoutHom
      (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) h_inv).symm.trans
    ((LinearEquiv.ofTop _ h_ker).trans
      (LinearEquiv.prodCongr (firstCohomologyMulIntEquiv R M)
        (firstCohomologyMulIntEquiv R M)))

/-- Rank-two mod-`n` cohomology isomorphism
`FirstCohomology (ZMod n) FreeTwoAmalgam (TrivialMod (ZMod n)) ≃ₗ[ZMod n] ZMod n × ZMod n`. -/
noncomputable def firstCohomologyFreeTwoZModEquiv (n : ℕ) :
    FirstCohomology (ZMod n) FreeTwoAmalgam (TrivialMod (ZMod n)) ≃ₗ[ZMod n]
      ZMod n × ZMod n :=
  firstCohomologyFreeTwoEquiv (ZMod n) (ZMod n)

/-- Sharpness Counterexample 1a: on `ℤ * ℤ` with `ZMod p` coefficients, `H¹(Δ, ZMod p)` is
nontrivial (`2`-dimensional over `ZMod p`) and `twoDegeneracySum` is not injective. -/
theorem not_injective_twoDegeneracySum_freeTwoZMod (p : ℕ) [Fact p.Prime] :
    Nontrivial (FirstCohomology (ZMod p) FreeTwoAmalgam (TrivialMod (ZMod p))) ∧
      ¬ Function.Injective (twoDegeneracySum (ZMod p) freeTwoPushoutHom
        (M := TrivialMod (ZMod p)) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)) := by
  have hnt : Nontrivial (FirstCohomology (ZMod p) FreeTwoAmalgam (TrivialMod (ZMod p))) :=
    (firstCohomologyFreeTwoZModEquiv p).toEquiv.nontrivial
  refine ⟨hnt, ?_⟩
  rw [twoDegeneracySum_injective_iff_of_trivial freeTwoPushoutHom
    (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)]
  rcases hnt with ⟨x, y, hxy⟩
  intro hsub
  exact hxy (Subsingleton.elim x y)

/-- Pushout diagram `(b : Bool) → Multiplicative ℤ →* Multiplicative ℤ` along `MonoidHom.id`. -/
def diagIntPushoutHom : (_b : Bool) → Multiplicative ℤ →* Multiplicative ℤ :=
  fun _ ↦ MonoidHom.id (Multiplicative ℤ)

/-- Group isomorphism `Monoid.PushoutI diagIntPushoutHom ≃* Multiplicative ℤ`. -/
noncomputable def diagIntAmalgamMulEquiv :
    Monoid.PushoutI diagIntPushoutHom ≃* Multiplicative ℤ where
  toFun := Monoid.PushoutI.lift
    (fun _ ↦ MonoidHom.id (Multiplicative ℤ))
    (MonoidHom.id (Multiplicative ℤ))
    (fun _ ↦ MonoidHom.ext fun _ ↦ rfl)
  invFun := Monoid.PushoutI.of (φ := diagIntPushoutHom) false
  left_inv x := by
    refine Monoid.PushoutI.induction_on
      (motive := fun x ↦ Monoid.PushoutI.of (φ := diagIntPushoutHom) false
        (Monoid.PushoutI.lift (fun _ ↦ MonoidHom.id _) (MonoidHom.id _)
          (fun _ ↦ MonoidHom.ext fun _ ↦ rfl) x) = x)
      x ?_ ?_ ?_
    · intro b g
      cases b with
      | false =>
        rw [Monoid.PushoutI.lift_of (φ := diagIntPushoutHom) (i := false)]
        rfl
      | true =>
        rw [Monoid.PushoutI.lift_of (φ := diagIntPushoutHom) (i := true)]
        change Monoid.PushoutI.of (φ := diagIntPushoutHom) false (diagIntPushoutHom false g) =
          Monoid.PushoutI.of (φ := diagIntPushoutHom) true (diagIntPushoutHom true g)
        rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]
    · intro h
      rw [Monoid.PushoutI.lift_base]
      exact Monoid.PushoutI.of_apply_eq_base diagIntPushoutHom false h
    · intro u v hu hv
      rw [map_mul, map_mul, hu, hv]
  right_inv g := Monoid.PushoutI.lift_of (φ := diagIntPushoutHom) (i := false) _ _ _ g
  map_mul' := map_mul _

/-- Sharpness Counterexample 1b (non-trivial base `G₀ = Multiplicative ℤ`): every `c ≠ 0` gives a
non-zero anti-diagonal pair `(c, -c) ∈ ker(twoDegeneracySum)`. -/
theorem antiDiag_mem_ker_twoDegeneracySum_diagInt {R M : Type*} [CommRing R]
    [AddCommGroup M] [Module R M]
    {c : FirstCohomology R (Multiplicative ℤ) (TrivialMod M)} (hc : c ≠ 0) :
    (c, -c) ≠ 0 ∧
      (c, -c) ∈ LinearMap.ker (twoDegeneracySum R diagIntPushoutHom
        (M := TrivialMod M) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)) := by
  refine ⟨fun h0 ↦ hc (congrArg Prod.fst h0), ?_⟩
  rw [LinearMap.mem_ker, twoDegeneracySum_apply]
  change resH1 R (MonoidHom.id _) _ c + resH1 R (MonoidHom.id _) _ (-c) = 0
  rw [resH1_id, LinearMap.id_apply, LinearMap.id_apply, add_neg_cancel]

/-- Unconditional non-injectivity of `twoDegeneracySum` on `diagIntPushoutHom` over `ZMod p`. -/
theorem not_injective_twoDegeneracySum_diagInt_zmod (p : ℕ) [Fact p.Prime] :
    ¬ Function.Injective (twoDegeneracySum (ZMod p) diagIntPushoutHom
      (M := TrivialMod (ZMod p)) (fun _ _ _ ↦ rfl) (fun _ _ ↦ rfl)) := by
  intro hinj
  let c : FirstCohomology (ZMod p) (Multiplicative ℤ) (TrivialMod (ZMod p)) :=
    (firstCohomologyMulIntEquiv (ZMod p) (ZMod p)).symm 1
  have hc : c ≠ 0 := by
    intro h0
    have h1 : (1 : ZMod p) = 0 := by
      calc
        (1 : ZMod p) = firstCohomologyMulIntEquiv (ZMod p) (ZMod p) c :=
          (LinearEquiv.apply_symm_apply _ 1).symm
        _ = 0 := by rw [h0, map_zero]
    exact one_ne_zero h1
  rcases antiDiag_mem_ker_twoDegeneracySum_diagInt hc with ⟨hne, hker⟩
  exact hne (hinj (hker.trans (map_zero _).symm))

/-!
### Sharpness Counterexample 2: `(ZMod 2) * (ZMod 2)` with Sign Action `-1` on `ℤ`
-/

/-- Pushout diagram `(b : Bool) → Unit →* Multiplicative (ZMod 2)` for `(ZMod 2) * (ZMod 2)`. -/
def dihedralPushoutHom : (_b : Bool) → Unit →* Multiplicative (ZMod 2) := fun _ ↦ 1

/-- Infinite dihedral amalgam `(Multiplicative (ZMod 2)) *_{Unit} (Multiplicative (ZMod 2))`. -/
abbrev DihedralAmalgam : Type := Monoid.PushoutI dihedralPushoutHom

/-- Integer module carrier equipped with the sign action `-1` of both `ZMod 2` factors. -/
@[ext]
structure SignInt where
  /-- Underlying integer value. -/
  val : ℤ

/-- Zero element of `SignInt`. -/
scoped instance instZeroSignInt : Zero SignInt := ⟨⟨0⟩⟩

/-- Addition on `SignInt`. -/
scoped instance instAddSignInt : Add SignInt := ⟨fun a b ↦ ⟨a.val + b.val⟩⟩

/-- Negation on `SignInt`. -/
scoped instance instNegSignInt : Neg SignInt := ⟨fun a ↦ ⟨-a.val⟩⟩

/-- Subtraction on `SignInt`. -/
scoped instance instSubSignInt : Sub SignInt := ⟨fun a b ↦ ⟨a.val - b.val⟩⟩

/-- `ℕ`-scalar multiplication on `SignInt`. -/
scoped instance instNSMulSignInt : SMul ℕ SignInt := ⟨fun n a ↦ ⟨n • a.val⟩⟩

/-- `ℤ`-scalar multiplication on `SignInt`. -/
scoped instance instZSMulSignInt : SMul ℤ SignInt := ⟨fun n a ↦ ⟨n * a.val⟩⟩

/-- Scoped additive commutative group structure on `SignInt`. -/
scoped instance instAddCommGroupSignInt : AddCommGroup SignInt :=
  Function.Injective.addCommGroup SignInt.val
    (fun _ _ h ↦ SignInt.ext h) rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ zsmul_eq_mul _ _)

/-- Scoped `ℤ`-module structure on `SignInt`. -/
scoped instance instModuleSignInt : Module ℤ SignInt :=
  Function.Injective.module ℤ ⟨⟨SignInt.val, rfl⟩, fun _ _ ↦ rfl⟩
    (fun _ _ h ↦ SignInt.ext h) (fun _ _ ↦ (zsmul_eq_mul _ _).symm)

/-- Non-trivial sign character `Multiplicative (ZMod 2) →* ℤˣ` sending the generator to `-1`. -/
def zmodTwoSignUnit : Multiplicative (ZMod 2) →* ℤˣ where
  toFun g := (-1 : ℤˣ) ^ (Multiplicative.toAdd g).val
  map_one' := rfl
  map_mul' g h := by
    let a : ZMod 2 := Multiplicative.toAdd g
    let b : ZMod 2 := Multiplicative.toAdd h
    change (-1 : ℤˣ) ^ (a + b).val = (-1 : ℤˣ) ^ a.val * (-1 : ℤˣ) ^ b.val
    rw [ZMod.val_add, ← pow_add]
    have hmod : a.val + b.val = 2 * ((a.val + b.val) / 2) + (a.val + b.val) % 2 :=
      (Nat.div_add_mod (a.val + b.val) 2).symm
    have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
    conv_rhs => rw [hmod, pow_add, pow_mul, hsq, one_pow, one_mul]

/-- Amalgamated sign character `DihedralAmalgam →* ℤˣ` sending both generators to `-1`. -/
noncomputable def dihedralSignUnit : DihedralAmalgam →* ℤˣ :=
  Monoid.PushoutI.lift (φ := dihedralPushoutHom)
    (fun _ ↦ zmodTwoSignUnit)
    (zmodTwoSignUnit.comp (dihedralPushoutHom false))
    (fun _ ↦ rfl)

/-- Evaluating `dihedralSignUnit` on `Monoid.PushoutI.of b g` recovers `zmodTwoSignUnit g`. -/
@[simp]
theorem dihedralSignUnit_of (b : Bool) (g : Multiplicative (ZMod 2)) :
    dihedralSignUnit (Monoid.PushoutI.of (φ := dihedralPushoutHom) b g) = zmodTwoSignUnit g :=
  Monoid.PushoutI.lift_of (φ := dihedralPushoutHom)
    (fun _ ↦ zmodTwoSignUnit) (zmodTwoSignUnit.comp (dihedralPushoutHom false)) (fun _ ↦ rfl) g

/-- Trivial `Unit`-action on `SignInt`. -/
scoped instance instDistribMulActionUnitSignInt : DistribMulAction Unit SignInt where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl

/-- `SMulCommClass Unit ℤ SignInt`. -/
scoped instance instSMulCommClassUnitSignInt : SMulCommClass Unit ℤ SignInt where
  smul_comm _ _ _ := rfl

/-- Sign `DistribMulAction` of `Multiplicative (ZMod 2)` on `SignInt`. -/
scoped instance instDistribMulActionZModTwoSignInt :
    DistribMulAction (Multiplicative (ZMod 2)) SignInt where
  smul g m := ⟨(zmodTwoSignUnit g : ℤ) * m.val⟩
  one_smul m := SignInt.ext (one_mul m.val)
  mul_smul g h m := SignInt.ext (by
    change (zmodTwoSignUnit (g * h) : ℤ) * m.val =
      (zmodTwoSignUnit g : ℤ) * ((zmodTwoSignUnit h : ℤ) * m.val)
    rw [map_mul, Units.val_mul, mul_assoc])
  smul_zero _ := SignInt.ext (mul_zero _)
  smul_add _ a b := SignInt.ext (mul_add _ a.val b.val)

/-- `SMulCommClass (Multiplicative (ZMod 2)) ℤ SignInt`. -/
scoped instance instSMulCommClassZModTwoSignInt :
    SMulCommClass (Multiplicative (ZMod 2)) ℤ SignInt where
  smul_comm g r m := SignInt.ext (mul_left_comm (zmodTwoSignUnit g : ℤ) r m.val)

/-- Lifted sign `DistribMulAction` of `DihedralAmalgam` on `SignInt`. -/
noncomputable scoped instance instDistribMulActionDihedralSignInt :
    DistribMulAction (Monoid.PushoutI dihedralPushoutHom) SignInt where
  smul x m := ⟨(dihedralSignUnit x : ℤ) * m.val⟩
  one_smul m := SignInt.ext (one_mul m.val)
  mul_smul x y m := SignInt.ext (by
    change (dihedralSignUnit (x * y) : ℤ) * m.val =
      (dihedralSignUnit x : ℤ) * ((dihedralSignUnit y : ℤ) * m.val)
    rw [map_mul, Units.val_mul, mul_assoc])
  smul_zero _ := SignInt.ext (mul_zero _)
  smul_add _ a b := SignInt.ext (mul_add _ a.val b.val)

/-- `SMulCommClass (Monoid.PushoutI dihedralPushoutHom) ℤ SignInt`. -/
scoped instance instSMulCommClassDihedralSignInt :
    SMulCommClass (Monoid.PushoutI dihedralPushoutHom) ℤ SignInt where
  smul_comm x r m := SignInt.ext (mul_left_comm (dihedralSignUnit x : ℤ) r m.val)

/-- Compatibility of `DihedralAmalgam` and `Multiplicative (ZMod 2)` actions on `SignInt`. -/
theorem dihedral_smul_of_signInt (b : Bool) (g : Multiplicative (ZMod 2)) (m : SignInt) :
    Monoid.PushoutI.of (φ := dihedralPushoutHom) b g • m = g • m := by
  apply SignInt.ext
  change (dihedralSignUnit (Monoid.PushoutI.of b g) : ℤ) * m.val =
    (zmodTwoSignUnit g : ℤ) * m.val
  rw [dihedralSignUnit_of]

/-- Compatibility of `DihedralAmalgam` and `Unit` actions on `SignInt`. -/
theorem dihedral_smul_base_signInt (h : Unit) (m : SignInt) :
    Monoid.PushoutI.base dihedralPushoutHom h • m = h • m := by
  have hh : h = 1 := Subsingleton.elim h 1
  rw [hh, map_one, one_smul, one_smul]

/-- On `Unit`, all of `SignInt` is invariant (`SignInt^{Unit} = ⊤`). -/
theorem invariantSubmodule_unit_signInt : invariantSubmodule ℤ Unit SignInt = ⊤ :=
  invariantSubmodule_eq_top_of_trivial (fun _ _ ↦ rfl)

/-- Under the `-1` sign action of `ZMod 2`, the invariant submodule `SignInt^{ZMod 2}` is `⊥`. -/
theorem invariantSubmodule_zmodTwo_signInt :
    invariantSubmodule ℤ (Multiplicative (ZMod 2)) SignInt = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro m hm
  have hgen := congrArg SignInt.val (hm (Multiplicative.ofAdd (1 : ZMod 2)))
  change (-1 : ℤ) * m.val = m.val at hgen
  have hm0 : m.val = 0 := by omega
  exact SignInt.ext hm0

/-- Failure of invariant-sum condition: `SignInt^{G₁} ⊔ SignInt^{G₂} = ⊥ ≠ ⊤ = SignInt^{G₀}`. -/
theorem sup_invariantSubmodule_ne_base_dihedral_signInt :
    invariantSubmodule ℤ (Multiplicative (ZMod 2)) SignInt ⊔
        invariantSubmodule ℤ (Multiplicative (ZMod 2)) SignInt ≠
      invariantSubmodule ℤ Unit SignInt := by
  rw [invariantSubmodule_zmodTwo_signInt, bot_sup_eq, invariantSubmodule_unit_signInt]
  intro hbot
  have h1 : (⟨1⟩ : SignInt) ∈ (⊤ : Submodule ℤ SignInt) := trivial
  rw [← hbot, Submodule.mem_bot] at h1
  exact one_ne_zero (congrArg SignInt.val h1)

/-- Non-coboundary connecting class `δ(1) ∈ H¹(DihedralAmalgam, SignInt)`. -/
noncomputable def dihedralConnectingClass : FirstCohomology ℤ DihedralAmalgam SignInt :=
  connectingMap ℤ dihedralPushoutHom dihedral_smul_of_signInt dihedral_smul_base_signInt
    ⟨⟨1⟩, fun _ ↦ rfl⟩

/-- Sharpness Counterexample 2: on `DihedralAmalgam` acting by `-1` on `SignInt`,
`dihedralConnectingClass` is a non-zero class in `ker(amalgamResPair)`, proving `amalgamResPair`
is not injective when `M^{G₀} ≠ M^{G₁} + M^{G₂}`. -/
theorem dihedralConnectingClass_ne_zero_and_mem_ker_amalgamResPair :
    dihedralConnectingClass ≠ 0 ∧
      dihedralConnectingClass ∈
        LinearMap.ker (amalgamResPair ℤ dihedralPushoutHom dihedral_smul_of_signInt) ∧
      ¬ Function.Injective (amalgamResPair ℤ dihedralPushoutHom dihedral_smul_of_signInt) := by
  have hmem : dihedralConnectingClass ∈
      LinearMap.ker (amalgamResPair ℤ dihedralPushoutHom dihedral_smul_of_signInt) := by
    rw [ker_amalgamResPair_eq_range_connectingMap dihedralPushoutHom
      dihedral_smul_of_signInt dihedral_smul_base_signInt]
    exact ⟨⟨⟨1⟩, fun _ ↦ rfl⟩, rfl⟩
  have hne : dihedralConnectingClass ≠ 0 := by
    intro h0
    have hker : (⟨⟨1⟩, fun _ ↦ rfl⟩ : invariantSubmodule ℤ Unit SignInt) ∈
        LinearMap.ker (connectingMap ℤ dihedralPushoutHom
          dihedral_smul_of_signInt dihedral_smul_base_signInt) := h0
    rw [mem_ker_connectingMap_iff, invariantSubmodule_zmodTwo_signInt,
      bot_sup_eq, Submodule.mem_bot] at hker
    exact one_ne_zero (congrArg SignInt.val hker)
  exact ⟨hne, hmem, fun hinj ↦ hne (hinj (hmem.trans (map_zero _).symm))⟩

/-- Explicit `ℤ`-linear isomorphism `ker(amalgamResPair) ≃ₗ[ℤ] ℤ` on `DihedralAmalgam` with
`SignInt` coefficients. -/
noncomputable def kerAmalgamResPairDihedralEquivInt :
    LinearMap.ker (amalgamResPair ℤ dihedralPushoutHom dihedral_smul_of_signInt) ≃ₗ[ℤ] ℤ := by
  have hinj : Function.Injective (connectingMap ℤ dihedralPushoutHom
      dihedral_smul_of_signInt dihedral_smul_base_signInt) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro m₀ hm₀
    rw [mem_ker_connectingMap_iff, invariantSubmodule_zmodTwo_signInt,
      bot_sup_eq, Submodule.mem_bot] at hm₀
    exact Subtype.ext hm₀
  have htop : LinearEquiv (RingHom.id ℤ) (invariantSubmodule ℤ Unit SignInt) ℤ :=
    (LinearEquiv.ofTop _ invariantSubmodule_unit_signInt).trans
      { toFun := SignInt.val
        invFun := SignInt.mk
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun r a ↦ zsmul_eq_mul a.val r }
  exact (LinearEquiv.ofEq _ _
      (ker_amalgamResPair_eq_range_connectingMap dihedralPushoutHom
        dihedral_smul_of_signInt dihedral_smul_base_signInt)).trans
    ((LinearEquiv.ofInjective _ hinj).symm.trans htop)

end AmalgamCounterexamples

end NumberTheory.GaloisRepresentations.AmalgamMayerVietoris
