module

public import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Localization
public import PaperLib.AlgebraicTopology.Spectra.Stable.OrthogonalGroupAction
public import PaperLib.Analysis.CStarAlgebra.KasparovAssembly.ClassifyingSpace
public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType

import PaperLib.AlgebraicTopology.ChromaticHomotopy.ChromaticTower.Fracture
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Shift.CommShift
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic.Linarith

/-!
# Equivariant Orthogonal Representations, Stable Categories, and Isotropy Families

Under standard Lean axioms, this module develops the foundational structures for genuine
equivariant stable homotopy theory over a finite group `G`:
1. Direct-sum `RO(G)`-graded calculus (`orthogonalDirectSum`, `orthogonalDirectSum_fixedDim`) on
   `PaperLib.AlgebraicTopology.OrthogonalRep`, the axiomatized Euler and orientation ring
   `ROGradedEulerRing`, and the concrete non-degenerate `C₂` model `c2EulerRing`.
2. `EquivariantStableCategory`, Spanier–Whitehead self-duality (`swSelfDualityHomEquiv`),
   Adams transfer ambidexterity (`adamsTransferEquiv`), and Mackey restriction/transfer duality.
3. Subgroup families (`properSubconjugateFamily`, `closureBelowFamily`) reusing
   `PaperLib.ClassifyingSpace.IsSubgroupFamily`.
4. `EquivariantFixedCategory`, `famTorsion`, Bousfield isotropy localization
   `isotropyLocalization`, `singleOrbitSlice`, canonical family transitions `eFamTransition` and
   `eTildeTransition`, and torsion vanishing `geomFixed_isZero_of_properTorsion`.

## Main definitions

- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.orthogonalDirectSum`,
  `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.ROGradedEulerRing`,
  `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.c2EulerRing`.
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.EquivariantStableCategory`
  (`orbitSpectrum`, `adamsTransferEquiv`, `swSelfDualityHomEquiv`).
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.properSubconjugateFamily`,
  `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.closureBelowFamily`.
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.EquivariantFixedCategory`
  (`isotropyLocalization`, `singleOrbitSlice`, `catToGeomFixed`, `tateComparisonTriangleHom`).

## Main results

- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.orthogonalDirectSum_fixedDim`,
  `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.c2EulerRing_signRep_nondeg`.
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.EquivariantStableCategory`
  (`.wirthmullerIso_indCoind_mackeyDual`).
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck`
  (`.isSubgroupFamily_properSubconjugateFamily`, `.isSubgroupFamily_closureBelowFamily`,
  `.properSubconjugateFamily_top_eq_trivialSubgroupFamily_of_prime_card`).
- `PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck.EquivariantFixedCategory`
  (`.eFamTransition_comp_eFamIncl`, `.geomFixed_isZero_of_properTorsion`,
  `.isotropySeparation_geometricFixed_exact`, `.catToGeomFixed_fiber_distTriang`,
  `.isIso_catToGeomFixed_of_isZero_eFam`, `.catToGeomFixed_eq_zero_of_properTorsion`,
  `.geometricVsCategorical_tateComparison`).

## References

- L. G. Lewis, J. P. May, and M. Steinberger, *Equivariant Stable Homotopy Theory*, Lecture Notes
  in Mathematics 1213, Springer, 1986.
- T. tom Dieck, *Transformation Groups*, De Gruyter Studies in Mathematics 8, 1987.
- M. A. Hill, M. J. Hopkins, and D. C. Ravenel, *On the nonexistence of elements of Kervaire
  invariant one*, Annals of Mathematics 184 (2016), 1–262.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.Pretriangulated
open PaperLib.AlgebraicTopology (OrthogonalRep)

namespace PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck

universe v u w

/-! ### 1. `RO(G)`-Graded Representation Calculus, Euler Classes, and Orientation Classes -/

section OrthogonalRepDirectSum

variable {G : Type u} [Group G]

/-- Characterization of membership in `(V.fixedSubmodule H)`. -/
@[grind =]
theorem mem_orthogonalFixedSubmodule_iff (V : OrthogonalRep G) (H : Subgroup G)
    (v : EuclideanSpace ℝ (Fin V.dim)) :
    v ∈ V.fixedSubmodule H ↔ ∀ h ∈ H, V.ρ h v = v := Iff.rfl

private noncomputable def leftBlock {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ v.ofLp (Fin.castAdd n i))

private noncomputable def rightBlock {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ v.ofLp (Fin.natAdd m j))

private lemma leftBlock_appendEuclidean {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : leftBlock (appendEuclidean u w) = u := by
  ext i
  change Fin.append u.ofLp w.ofLp (Fin.castAdd n i) = u.ofLp i
  simp

private lemma rightBlock_appendEuclidean {m n : ℕ} (u : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) : rightBlock (appendEuclidean u w) = w := by
  ext j
  change Fin.append u.ofLp w.ofLp (Fin.natAdd m j) = w.ofLp j
  simp

private lemma appendEuclidean_left_right {m n : ℕ} (v : EuclideanSpace ℝ (Fin (m + n))) :
    appendEuclidean (leftBlock v) (rightBlock v) = v := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · change Fin.append (leftBlock v).ofLp (rightBlock v).ofLp (Fin.castAdd n i) = _
    rw [Fin.append_left]; rfl
  · change Fin.append (leftBlock v).ofLp (rightBlock v).ofLp (Fin.natAdd m j) = _
    rw [Fin.append_right]; rfl

/-- Orthogonal direct sum `V ⊕ W` on `EuclideanSpace ℝ (Fin (V.dim + W.dim))` with
block-diagonal orthogonal `G`-action (via `OrthogonalRep.add`). -/
noncomputable abbrev orthogonalDirectSum (V W : OrthogonalRep G) : OrthogonalRep G :=
  V.add W

/-- Dimension of the orthogonal direct sum equals the sum of dimensions. -/
@[simp, grind =]
theorem orthogonalDirectSum_dim (V W : OrthogonalRep G) :
    (orthogonalDirectSum V W).dim = V.dim + W.dim := rfl

private lemma add_rho_appendEuclidean (V W : OrthogonalRep G) (g : G)
    (u : EuclideanSpace ℝ (Fin V.dim)) (w : EuclideanSpace ℝ (Fin W.dim)) :
    (V.add W).ρ g (appendEuclidean u w) = appendEuclidean (V.ρ g u) (W.ρ g w) := by
  rw [← V.orthGroupToLinearIsometryEquiv_toOrthogonalGroup g,
    ← W.orthGroupToLinearIsometryEquiv_toOrthogonalGroup g,
    appendEuclidean_orthBlockDiag]
  rfl

private lemma add_rho_apply (V W : OrthogonalRep G) (g : G)
    (v : EuclideanSpace ℝ (Fin (V.dim + W.dim))) :
    (V.add W).ρ g v = appendEuclidean (V.ρ g (leftBlock v)) (W.ρ g (rightBlock v)) := by
  conv_lhs => rw [← appendEuclidean_left_right v]
  exact add_rho_appendEuclidean V W g (leftBlock v) (rightBlock v)

private noncomputable def directSumFixedEquiv (V W : OrthogonalRep G) (H : Subgroup G) :
    (orthogonalDirectSum V W).fixedSubmodule H ≃ₗ[ℝ]
      V.fixedSubmodule H × W.fixedSubmodule H where
  toFun v :=
    (⟨leftBlock v.1, fun h hh ↦ by
        have hv := congrArg leftBlock (v.2 h hh)
        have hrho := add_rho_apply V W h v.1
        change leftBlock ((V.add W).ρ h v.1) = leftBlock v.1 at hv
        rw [hrho, leftBlock_appendEuclidean] at hv
        exact hv⟩,
     ⟨rightBlock v.1, fun h hh ↦ by
        have hv := congrArg rightBlock (v.2 h hh)
        have hrho := add_rho_apply V W h v.1
        change rightBlock ((V.add W).ρ h v.1) = rightBlock v.1 at hv
        rw [hrho, rightBlock_appendEuclidean] at hv
        exact hv⟩)
  invFun p := ⟨appendEuclidean p.1.1 p.2.1, fun h hh ↦ by
    dsimp only [orthogonalDirectSum]
    rw [add_rho_appendEuclidean, p.1.2 h hh, p.2.2 h hh]⟩
  map_add' _ _ := by ext <;> rfl
  map_smul' _ _ := by ext <;> rfl
  left_inv v := Subtype.ext (appendEuclidean_left_right v.1)
  right_inv p := by ext <;> simp [leftBlock_appendEuclidean, rightBlock_appendEuclidean]

/-- Fixed-point dimension is additive under orthogonal direct sum:
`dim_ℝ((V ⊕ W)^H) = dim_ℝ(V^H) + dim_ℝ(W^H)`. -/
@[simp, grind =]
theorem orthogonalDirectSum_fixedDim (V W : OrthogonalRep G) (H : Subgroup G) :
    (orthogonalDirectSum V W).fixedDim H = V.fixedDim H + W.fixedDim H := by
  change Module.finrank ℝ ((orthogonalDirectSum V W).fixedSubmodule H) =
    Module.finrank ℝ (V.fixedSubmodule H) + Module.finrank ℝ (W.fixedSubmodule H)
  rw [(directSumFixedEquiv V W H).finrank_eq, Module.finrank_prod]

/-- Virtual fixed-point stem is additive under orthogonal direct sum. -/
theorem orthogonalDirectSum_virtualFixedStem (V W V' W' : OrthogonalRep G) (H : Subgroup G) :
    (orthogonalDirectSum V W).virtualFixedStem (orthogonalDirectSum V' W') H =
      V.virtualFixedStem V' H + W.virtualFixedStem W' H := by
  change (((orthogonalDirectSum V W).fixedDim H : ℤ) -
      ((orthogonalDirectSum V' W').fixedDim H : ℤ)) =
    ((V.fixedDim H : ℤ) - (V'.fixedDim H : ℤ)) + ((W.fixedDim H : ℤ) - (W'.fixedDim H : ℤ))
  simp only [orthogonalDirectSum_fixedDim, Nat.cast_add]
  ring

end OrthogonalRepDirectSum

/-- An **`RO(G)`-graded Euler and orientation ring** over a finite group `G`, assigning to each
subgroup `H ≤ G` a commutative ring `ring H` with functorial restrictions `res`, Euler classes
`euler H V` (`a_V`), and orientation classes `orient H V` (`u_V`) satisfying the Hill–Hopkins–
Ravenel / Lewis–May–Steinberger multiplicativity, vanishing, and Gold coherence axioms. -/
structure ROGradedEulerRing (G : Type u) [Group G] [Finite G] where
  /-- Commutative ring assigned to subgroup `H ≤ G`. -/
  ring : Subgroup G → Type w
  /-- Commutative ring structure on `ring H`. -/
  [commRing : ∀ H : Subgroup G, CommRing (ring H)]
  /-- Functorial restriction ring homomorphism `ring H →+* ring K` for `K ≤ H`. -/
  res : ∀ {K H : Subgroup G}, K ≤ H → ring H →+* ring K
  /-- Restriction along `H ≤ H` is the identity. -/
  res_refl : ∀ H : Subgroup G, res (le_rfl : H ≤ H) = RingHom.id (ring H)
  /-- Contravariant functoriality of restriction along `J ≤ K ≤ H`. -/
  res_comp : ∀ {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H),
    (res hJK).comp (res hKH) = res (hJK.trans hKH)
  /-- Euler class `a_V ∈ ring H` of an orthogonal representation `V`. -/
  euler : ∀ H : Subgroup G, OrthogonalRep G → ring H
  /-- Orientation class `u_V ∈ ring H` of an orthogonal representation `V`. -/
  orient : ∀ H : Subgroup G, OrthogonalRep G → ring H
  /-- Euler class of the zero-dimensional representation is `1`. -/
  euler_trivial : ∀ H : Subgroup G, euler H (OrthogonalRep.trivial G 0) = 1
  /-- Multiplicativity of Euler classes under direct sum: `a_{V ⊕ W} = a_V · a_W`. -/
  euler_directSum : ∀ (H : Subgroup G) (V W : OrthogonalRep G),
    euler H (orthogonalDirectSum V W) = euler H V * euler H W
  /-- Vanishing of `a_V` whenever `dim_ℝ(V^H) > 0`. -/
  euler_eq_zero_of_fixedDim_pos : ∀ (H : Subgroup G) (V : OrthogonalRep G),
    0 < V.fixedDim H → euler H V = 0
  /-- Restriction compatibility of Euler classes: `res_K^H(a_V) = a_V`. -/
  res_euler : ∀ {K H : Subgroup G} (h : K ≤ H) (V : OrthogonalRep G),
    res h (euler H V) = euler K V
  /-- Orientation class of any `n`-dimensional trivial representation is `1`. -/
  orient_trivial : ∀ (H : Subgroup G) (n : ℕ), orient H (OrthogonalRep.trivial G n) = 1
  /-- Multiplicativity of orientation classes under direct sum: `u_{V ⊕ W} = u_V · u_W`. -/
  orient_directSum : ∀ (H : Subgroup G) (V W : OrthogonalRep G),
    orient H (orthogonalDirectSum V W) = orient H V * orient H W
  /-- Restriction compatibility of orientation classes: `res_K^H(u_V) = u_V`. -/
  res_orient : ∀ {K H : Subgroup G} (h : K ≤ H) (V : OrthogonalRep G),
    res h (orient H V) = orient K V
  /-- Orientation class of an `H`-fixed representation (`dim_ℝ(V^H) = dim V`) is `1`. -/
  orient_eq_one_of_fixedDim_eq_dim : ∀ (H : Subgroup G) (V : OrthogonalRep G),
    V.fixedDim H = V.dim → orient H V = 1
  /-- HHR Gold-coherence: for `V.dim = W.dim` and `K ≤ H` on which `V` is fixed (`V^K = V`),
  `res_K^H(a_W · u_V) = a_W` in `ring K`. -/
  gold_relation : ∀ {K H : Subgroup G} (h : K ≤ H) (V W : OrthogonalRep G),
    V.dim = W.dim → V.fixedDim K = V.dim →
      res h (euler H W * orient H V) = euler K W

attribute [instance] ROGradedEulerRing.commRing

namespace ROGradedEulerRing

variable {G : Type u} [Group G] [Finite G] (E : ROGradedEulerRing.{u, w} G)

/-- Any representation containing a positive-dimensional trivial summand has vanishing Euler class.
-/
theorem euler_directSum_trivial_eq_zero (H : Subgroup G) {n : ℕ} (hn : 0 < n)
    (V : OrthogonalRep G) :
    E.euler H (orthogonalDirectSum (OrthogonalRep.trivial G n) V) = 0 := by
  apply E.euler_eq_zero_of_fixedDim_pos
  rw [orthogonalDirectSum_fixedDim, OrthogonalRep.fixedDim_trivial]
  omega

/-- Restricting `euler H V` to the trivial subgroup `⊥ ≤ H` yields `0` whenever `0 < V.dim`. -/
theorem res_bot_euler_eq_zero (H : Subgroup G) {V : OrthogonalRep G} (hV : 0 < V.dim) :
    E.res (bot_le : ⊥ ≤ H) (E.euler H V) = 0 := by
  rw [E.res_euler]
  apply E.euler_eq_zero_of_fixedDim_pos
  rw [V.fixedDim_bot]
  exact hV

/-- Multiplying an Euler class by any Euler class with positive `H`-fixed dimension kills it. -/
theorem euler_mul_eq_zero_of_fixedDim_pos (H : Subgroup G) (V W : OrthogonalRep G)
    (hW : 0 < W.fixedDim H) :
    E.euler H (orthogonalDirectSum V W) = 0 := by
  rw [E.euler_directSum, E.euler_eq_zero_of_fixedDim_pos H W hW, mul_zero]

/-- Multiplicative restriction coherence of `euler H W * orient H V` along `K ≤ H`. -/
theorem res_euler_mul_orient {K H : Subgroup G} (h : K ≤ H) (V W : OrthogonalRep G) :
    E.res h (E.euler H W * E.orient H V) = E.euler K W * E.orient K V := by
  rw [map_mul, E.res_euler, E.res_orient]

/-- Restriction of `euler H W * orient H V` to `⊥` vanishes whenever `0 < W.dim`. -/
theorem res_bot_euler_mul_orient_eq_zero (H : Subgroup G) (V W : OrthogonalRep G)
    (hW : 0 < W.dim) :
    E.res (bot_le : ⊥ ≤ H) (E.euler H W * E.orient H V) = 0 := by
  rw [E.res_euler_mul_orient, ← E.res_euler (bot_le : ⊥ ≤ H) W,
    E.res_bot_euler_eq_zero H hW, zero_mul]

end ROGradedEulerRing

private def c2EulerSubring (H : Subgroup (Multiplicative (ZMod 2))) : Subring (Polynomial ℤ) where
  carrier := {p : Polynomial ℤ | H = ⊥ → ∃ c : ℤ, p = Polynomial.C c}
  mul_mem' ha hb h := by
    obtain ⟨ca, rfl⟩ := ha h; obtain ⟨cb, rfl⟩ := hb h; exact ⟨ca * cb, (map_mul _ _ _).symm⟩
  one_mem' _ := ⟨1, (map_one _).symm⟩
  add_mem' ha hb h := by
    obtain ⟨ca, rfl⟩ := ha h; obtain ⟨cb, rfl⟩ := hb h; exact ⟨ca + cb, (map_add _ _ _).symm⟩
  zero_mem' _ := ⟨0, (map_zero _).symm⟩
  neg_mem' ha h := by obtain ⟨ca, rfl⟩ := ha h; exact ⟨-ca, (map_neg _ _).symm⟩

private noncomputable def c2EulerRes {K H : Subgroup (Multiplicative (ZMod 2))} (_ : K ≤ H) :
    c2EulerSubring H →+* c2EulerSubring K := by
  classical
  exact
    { toFun := fun p ↦ if hK : K = ⊥ then
          ⟨Polynomial.C (p.1.eval 0), fun _ ↦ ⟨p.1.eval 0, rfl⟩⟩
        else ⟨p.1, fun hK' ↦ False.elim (hK hK')⟩
      map_one' := by split_ifs <;> apply Subtype.ext <;> simp
      map_mul' := fun a b ↦ by split_ifs <;> apply Subtype.ext <;> simp
      map_zero' := by split_ifs <;> apply Subtype.ext <;> simp
      map_add' := fun a b ↦ by split_ifs <;> apply Subtype.ext <;> simp }

private noncomputable def c2EulerVal (H : Subgroup (Multiplicative (ZMod 2)))
    (V : OrthogonalRep (Multiplicative (ZMod 2))) : c2EulerSubring H :=
  ⟨if V.fixedDim H = 0 then Polynomial.X ^ (V.dim - V.fixedDim H) else 0, fun hH ↦ by
    split_ifs with h0
    · have hdim : V.dim = 0 := by rw [← V.fixedDim_bot, ← hH, h0]
      exact ⟨1, by simp [hdim]⟩
    · exact ⟨0, by simp⟩⟩

private lemma c2Euler_res_euler {K H : Subgroup (Multiplicative (ZMod 2))} (h : K ≤ H)
    (V : OrthogonalRep (Multiplicative (ZMod 2))) :
    c2EulerRes h (c2EulerVal H V) = c2EulerVal K V := by
  classical
  apply Subtype.ext; dsimp [c2EulerRes, c2EulerVal]
  by_cases hK : K = ⊥
  · subst hK
    have hVK : V.fixedDim ⊥ = V.dim := V.fixedDim_bot
    by_cases hVH : V.fixedDim H = 0 <;> by_cases hdim : V.dim = 0
    · simp [hVH, hVK, hdim]
    · simp [hVH, hVK, hdim, zero_pow hdim]
    · have := V.fixedDim_le_dim H; omega
    · simp [hVH, hVK, hdim]
  · have : Fact (Nat.Prime (Nat.card (Multiplicative (ZMod 2)))) :=
      ⟨by rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
          exact Nat.prime_two⟩
    rcases Subgroup.eq_bot_or_eq_top_of_prime_card K with rfl | rfl
    · exact absurd rfl hK
    · have hHT : H = ⊤ := top_unique h; subst hHT; simp [hK]

/-- Concrete non-degenerate `ROGradedEulerRing` for `C₂ = Multiplicative (ZMod 2)`:
`ring ⊤ = ℤ[X]` with `euler ⊤ V = X^{V.dim}` when `V^{C₂} = 0` and `0` otherwise, and
`ring ⊥ = ℤ` with restriction evaluating at `X = 0`. -/
noncomputable def c2EulerRing : ROGradedEulerRing (Multiplicative (ZMod 2)) where
  ring H := c2EulerSubring H
  res := c2EulerRes
  res_refl H := by
    classical
    ext p; dsimp [c2EulerRes]
    split_ifs with hH
    · obtain ⟨c, hc⟩ := p.2 hH; simp [hc]
    · rfl
  res_comp {J K H} hJK _ := by
    classical
    ext p; dsimp [c2EulerRes]
    by_cases hJ : J = ⊥ <;> by_cases hK : K = ⊥
    · simp [hJ, hK]
    · simp [hJ, hK]
    · exact absurd (le_bot_iff.mp (hK ▸ hJK)) hJ
    · simp [hJ, hK]
  euler := c2EulerVal
  orient _ _ := 1
  euler_trivial H := Subtype.ext <| by
    have hdim : (OrthogonalRep.trivial (Multiplicative (ZMod 2)) 0).dim = 0 := rfl
    simp [c2EulerVal, OrthogonalRep.fixedDim_trivial, hdim]
  euler_directSum H V W := Subtype.ext <| by
    simp only [c2EulerVal, orthogonalDirectSum_fixedDim, orthogonalDirectSum_dim,
      Nat.add_eq_zero_iff, Subring.coe_mul]
    by_cases hV : V.fixedDim H = 0 <;> by_cases hW : W.fixedDim H = 0 <;> simp [hV, hW, pow_add]
  euler_eq_zero_of_fixedDim_pos H V hpos := Subtype.ext <| by simp [c2EulerVal, Nat.ne_of_gt hpos]
  res_euler := c2Euler_res_euler
  orient_trivial _ _ := rfl
  orient_directSum _ _ _ := by simp
  res_orient _ _ := by
    classical
    apply Subtype.ext; dsimp [c2EulerRes]; split_ifs <;> simp
  orient_eq_one_of_fixedDim_eq_dim _ _ _ := rfl
  gold_relation {K H} h _ W _ _ := by
    change c2EulerRes h (c2EulerVal H W * 1) = c2EulerVal K W
    rw [mul_one]; exact c2Euler_res_euler h W

/-- Non-degeneracy of `c2EulerRing`: the Euler class of the sign representation `σ` at `⊤`
is nonzero (`X ≠ 0`), while its restriction to `⊥` vanishes (`X(0) = 0`). -/
theorem c2EulerRing_signRep_nondeg :
    c2EulerRing.euler ⊤ OrthogonalRep.zmod2SignRep ≠ 0 ∧
      c2EulerRing.res (bot_le : ⊥ ≤ (⊤ : Subgroup (Multiplicative (ZMod 2))))
        (c2EulerRing.euler ⊤ OrthogonalRep.zmod2SignRep) = 0 := by
  have hdim : OrthogonalRep.zmod2SignRep.dim = 1 :=
    OrthogonalRep.zmod2SignRep.fixedDim_bot.symm.trans OrthogonalRep.fixedDim_bot_zmod2SignRep
  refine ⟨fun h0 ↦ ?_, c2EulerRing.res_bot_euler_eq_zero ⊤ (hdim ▸ Nat.one_pos)⟩
  unfold c2EulerRing at h0
  have hval := congrArg Subtype.val h0
  change (c2EulerVal ⊤ OrthogonalRep.zmod2SignRep).1 = 0 at hval
  simp [c2EulerVal, OrthogonalRep.fixedDim_top_zmod2SignRep, hdim, Polynomial.X_ne_zero] at hval

/-! ### 2. `EquivariantStableCategory`, Wirthmüller Isomorphism, and Mackey Duality -/

/-- A genuine equivariant stable homotopy framework over a finite group `G`, assigning to each
subgroup `H ≤ G` a preadditive symmetric monoidal pretriangulated category `Cat H` with
restriction functors `Res`, adjoint induction/coinduction functors `Ind` and `Coind`, the
Wirthmüller isomorphism `Ind h ≅ Coind h`, and the Frobenius projection formula `projIso`. -/
structure EquivariantStableCategory (G : Type u) [Group G] [Finite G] where
  /-- Equivariant stable category assigned to each subgroup `H ≤ G`. -/
  Cat : Subgroup G → Type w
  [catCategory : ∀ H : Subgroup G, Category.{v} (Cat H)]
  [catPreadditive : ∀ H : Subgroup G, Preadditive (Cat H)]
  [catHasZeroObject : ∀ H : Subgroup G, HasZeroObject (Cat H)]
  [catMonoidal : ∀ H : Subgroup G, MonoidalCategory (Cat H)]
  [catSymmetric : ∀ H : Subgroup G, SymmetricCategory (Cat H)]
  [catMonoidalPreadditive : ∀ H : Subgroup G, MonoidalPreadditive (Cat H)]
  [catHasShift : ∀ H : Subgroup G, HasShift (Cat H) ℤ]
  [catShiftAdditive : ∀ (H : Subgroup G) (n : ℤ), (shiftFunctor (Cat H) n).Additive]
  [catPretriangulated : ∀ H : Subgroup G, Pretriangulated (Cat H)]
  [catHasFiniteBiproducts : ∀ H : Subgroup G, HasFiniteBiproducts (Cat H)]
  /-- Restriction functor `Res_K^H : Cat H ⥤ Cat K` for `K ≤ H`. -/
  Res : ∀ {K H : Subgroup G}, K ≤ H → Cat H ⥤ Cat K
  [resAdditive : ∀ {K H : Subgroup G} (h : K ≤ H), (Res h).Additive]
  [resMonoidal : ∀ {K H : Subgroup G} (h : K ≤ H), (Res h).Monoidal]
  [resCommShift : ∀ {K H : Subgroup G} (h : K ≤ H), (Res h).CommShift ℤ]
  [resTriangulated : ∀ {K H : Subgroup G} (h : K ≤ H), (Res h).IsTriangulated]
  /-- Restriction along `H ≤ H` is naturally isomorphic to `𝟭 (Cat H)`. -/
  resReflIso : ∀ H : Subgroup G, Res (le_rfl : H ≤ H) ≅ 𝟭 (Cat H)
  /-- Contravariant functoriality of restriction along `J ≤ K ≤ H`. -/
  resCompIso : ∀ {J K H : Subgroup G} (hJK : J ≤ K) (hKH : K ≤ H),
    Res hKH ⋙ Res hJK ≅ Res (hJK.trans hKH)
  /-- Induction (left adjoint to `Res`) functor `Ind_K^H : Cat K ⥤ Cat H`. -/
  Ind : ∀ {K H : Subgroup G}, K ≤ H → Cat K ⥤ Cat H
  [indAdditive : ∀ {K H : Subgroup G} (h : K ≤ H), (Ind h).Additive]
  [indCommShift : ∀ {K H : Subgroup G} (h : K ≤ H), (Ind h).CommShift ℤ]
  [indTriangulated : ∀ {K H : Subgroup G} (h : K ≤ H), (Ind h).IsTriangulated]
  /-- Left adjunction `Ind h ⊣ Res h`. -/
  indAdj : ∀ {K H : Subgroup G} (h : K ≤ H), Ind h ⊣ Res h
  /-- Coinduction (right adjoint to `Res`) functor `Coind_K^H : Cat K ⥤ Cat H`. -/
  Coind : ∀ {K H : Subgroup G}, K ≤ H → Cat K ⥤ Cat H
  [coindAdditive : ∀ {K H : Subgroup G} (h : K ≤ H), (Coind h).Additive]
  /-- Right adjunction `Res h ⊣ Coind h`. -/
  coindAdj : ∀ {K H : Subgroup G} (h : K ≤ H), Res h ⊣ Coind h
  /-- Wirthmüller isomorphism `Ind h ≅ Coind h` for finite-index subgroup inclusions. -/
  wirthmullerIso : ∀ {K H : Subgroup G} (h : K ≤ H), Ind h ≅ Coind h
  /-- Right-handed Frobenius projection formula `(Ind h)(Y ⊗ Res h X) ≅ (Ind h)(Y) ⊗ X`. -/
  projIso : ∀ {K H : Subgroup G} (h : K ≤ H) (Y : Cat K) (X : Cat H),
    (Ind h).obj (Y ⊗ (Res h).obj X) ≅ (Ind h).obj Y ⊗ X
  /-- Left naturality of `projIso` in `Y : Cat K`. -/
  projIso_naturality_left : ∀ {K H : Subgroup G} (h : K ≤ H) {Y₁ Y₂ : Cat K}
    (g : Y₁ ⟶ Y₂) (X : Cat H), (Ind h).map (g ▷ (Res h).obj X) ≫ (projIso h Y₂ X).hom =
      (projIso h Y₁ X).hom ≫ ((Ind h).map g ▷ X)
  /-- Right naturality of `projIso` in `X : Cat H`. -/
  projIso_naturality_right : ∀ {K H : Subgroup G} (h : K ≤ H) (Y : Cat K)
    {X₁ X₂ : Cat H} (f : X₁ ⟶ X₂), (Ind h).map (Y ◁ (Res h).map f) ≫ (projIso h Y X₂).hom =
      (projIso h Y X₁).hom ≫ ((Ind h).obj Y ◁ f)

attribute [instance] EquivariantStableCategory.catCategory
  EquivariantStableCategory.catPreadditive EquivariantStableCategory.catHasZeroObject
  EquivariantStableCategory.catMonoidal EquivariantStableCategory.catSymmetric
  EquivariantStableCategory.catMonoidalPreadditive EquivariantStableCategory.catHasShift
  EquivariantStableCategory.catShiftAdditive EquivariantStableCategory.catPretriangulated
  EquivariantStableCategory.catHasFiniteBiproducts EquivariantStableCategory.resAdditive
  EquivariantStableCategory.resMonoidal EquivariantStableCategory.resCommShift
  EquivariantStableCategory.resTriangulated EquivariantStableCategory.indAdditive
  EquivariantStableCategory.indCommShift EquivariantStableCategory.indTriangulated
  EquivariantStableCategory.coindAdditive

namespace EquivariantStableCategory

variable {G : Type u} [Group G] [Finite G] (E : EquivariantStableCategory.{v, u, w} G)

/-- Homogeneous orbit suspension spectrum `G/H_+ = Ind_H^G(𝟙_ H)` in `E.Cat ⊤`. -/
@[expose] def orbitSpectrum (H : Subgroup G) : E.Cat ⊤ :=
  (E.Ind (le_top : H ≤ ⊤)).obj (𝟙_ (E.Cat H))

/-- Unfolding formula for `EquivariantStableCategory.orbitSpectrum`. -/
theorem orbitSpectrum_def (H : Subgroup G) :
    E.orbitSpectrum H = (E.Ind (le_top : H ≤ ⊤)).obj (𝟙_ (E.Cat H)) := rfl

/-- Induction–restriction adjunction equivalence `((Ind h).obj X ⟶ Y) ≃ (X ⟶ (Res h).obj Y)`. -/
def indHomEquiv {K H : Subgroup G} (h : K ≤ H) (X : E.Cat K) (Y : E.Cat H) :
    ((E.Ind h).obj X ⟶ Y) ≃ (X ⟶ (E.Res h).obj Y) :=
  (E.indAdj h).homEquiv X Y

/-- **Adams transfer / Wirthmüller ambidexterity equivalence**
`(Y ⟶ (Ind h).obj X) ≃ ((Res h).obj Y ⟶ X)`. -/
def adamsTransferEquiv {K H : Subgroup G} (h : K ≤ H) (Y : E.Cat H) (X : E.Cat K) :
    (Y ⟶ (E.Ind h).obj X) ≃ ((E.Res h).obj Y ⟶ X) :=
  (Iso.homCongr (Iso.refl Y) ((E.wirthmullerIso h).app X)).trans
    ((E.coindAdj h).homEquiv Y X).symm

/-- **Spanier–Whitehead self-duality** of `G/H_+`:
`(orbitSpectrum E H ⊗ X ⟶ Y) ≃ (X ⟶ orbitSpectrum E H ⊗ Y)`. -/
def swSelfDualityHomEquiv (H : Subgroup G) (X Y : E.Cat ⊤) :
    (E.orbitSpectrum H ⊗ X ⟶ Y) ≃ (X ⟶ E.orbitSpectrum H ⊗ Y) :=
  let h : H ≤ ⊤ := le_top
  ((Iso.homCongr (E.projIso h (𝟙_ (E.Cat H)) X).symm (Iso.refl Y)).trans
    (Iso.homCongr ((E.Ind h).mapIso (λ_ ((E.Res h).obj X))) (Iso.refl Y))).trans
    (((E.indAdj h).homEquiv ((E.Res h).obj X) Y).trans
      (((E.coindAdj h).homEquiv X ((E.Res h).obj Y)).trans
        ((Iso.homCongr (Iso.refl X) (((E.wirthmullerIso h).symm).app ((E.Res h).obj Y))).trans
          ((Iso.homCongr (Iso.refl X) ((E.Ind h).mapIso (λ_ ((E.Res h).obj Y)).symm)).trans
            (Iso.homCongr (Iso.refl X) (E.projIso h (𝟙_ (E.Cat H)) Y))))))

/-- Left naturality of `swSelfDualityHomEquiv` in `X : E.Cat ⊤`. -/
theorem swSelfDualityHomEquiv_naturality_left (H : Subgroup G) {X' X Y : E.Cat ⊤}
    (f : X' ⟶ X) (φ : E.orbitSpectrum H ⊗ X ⟶ Y) :
    E.swSelfDualityHomEquiv H X' Y ((E.orbitSpectrum H ◁ f) ≫ φ) =
      f ≫ E.swSelfDualityHomEquiv H X Y φ := by
  unfold swSelfDualityHomEquiv orbitSpectrum at *
  let h : H ≤ ⊤ := le_top
  have hL := (E.projIso_naturality_right h (𝟙_ (E.Cat H)) f).symm
  have hU : (E.Ind h).map (λ_ ((E.Res h).obj X')).inv ≫
        (E.Ind h).map (𝟙_ (E.Cat H) ◁ (E.Res h).map f) =
      (E.Ind h).map ((E.Res h).map f) ≫ (E.Ind h).map (λ_ ((E.Res h).obj X)).inv := by
    rw [← (E.Ind h).map_comp, ← (E.Ind h).map_comp, leftUnitor_inv_naturality]
  dsimp only [Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk]
  simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  rw [← Category.assoc ((E.projIso h (𝟙_ (E.Cat H)) X').hom), hL,
    ← Category.assoc ((E.Ind h).map (λ_ ((E.Res h).obj X')).inv),
    ← Category.assoc ((E.Ind h).map (λ_ ((E.Res h).obj X')).inv), hU,
    Category.assoc ((E.Ind h).map ((E.Res h).map f)),
    Category.assoc ((E.Ind h).map ((E.Res h).map f)),
    (E.indAdj h).homEquiv_naturality_left, (E.coindAdj h).homEquiv_naturality_left]
  simp only [Category.assoc]

/-- Right naturality of `swSelfDualityHomEquiv` in `Y : E.Cat ⊤`. -/
theorem swSelfDualityHomEquiv_naturality_right (H : Subgroup G) {X Y Y' : E.Cat ⊤}
    (φ : E.orbitSpectrum H ⊗ X ⟶ Y) (g : Y ⟶ Y') :
    E.swSelfDualityHomEquiv H X Y' (φ ≫ g) =
      E.swSelfDualityHomEquiv H X Y φ ≫ (E.orbitSpectrum H ◁ g) := by
  unfold swSelfDualityHomEquiv orbitSpectrum at *
  let h : H ≤ ⊤ := le_top
  dsimp only [Equiv.trans_apply, Iso.homCongr, Equiv.coe_fn_mk]
  simp only [Iso.refl_hom, Iso.refl_inv, Category.comp_id, Category.id_comp, Iso.symm_hom,
    Iso.symm_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  rw [← Category.assoc ((E.projIso h (𝟙_ (E.Cat H)) X).hom) φ g,
    ← Category.assoc ((E.Ind h).map (λ_ ((E.Res h).obj X)).inv) _ g,
    (E.indAdj h).homEquiv_naturality_right, (E.coindAdj h).homEquiv_naturality_right]
  have hW : (E.Coind h).map ((E.Res h).map g) ≫
        ((E.wirthmullerIso h).symm.app ((E.Res h).obj Y')).hom =
      ((E.wirthmullerIso h).symm.app ((E.Res h).obj Y)).hom ≫
        (E.Ind h).map ((E.Res h).map g) :=
    (E.wirthmullerIso h).inv.naturality ((E.Res h).map g)
  have hU : (E.Ind h).map ((E.Res h).map g) ≫ (E.Ind h).map (λ_ ((E.Res h).obj Y')).inv =
      (E.Ind h).map (λ_ ((E.Res h).obj Y)).inv ≫
        (E.Ind h).map (𝟙_ (E.Cat H) ◁ (E.Res h).map g) := by
    rw [← (E.Ind h).map_comp, ← (E.Ind h).map_comp, leftUnitor_inv_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc ((E.Coind h).map ((E.Res h).map g)) _, hW, Category.assoc,
    ← Category.assoc ((E.Ind h).map ((E.Res h).map g)) _, hU, Category.assoc,
    E.projIso_naturality_right h (𝟙_ (E.Cat H)) g]

/-- Canonical orbit-projection morphism `G/K_+ ⟶ G/H_+` for `K ≤ H`. -/
noncomputable def orbitProj {K H : Subgroup G} (hKH : K ≤ H) :
    E.orbitSpectrum K ⟶ E.orbitSpectrum H :=
  (E.indHomEquiv (le_top : K ≤ ⊤) (𝟙_ (E.Cat K)) (E.orbitSpectrum H)).symm <|
    (Functor.Monoidal.εIso (E.Res hKH)).hom ≫
      (E.Res hKH).map ((E.indAdj (le_top : H ≤ ⊤)).unit.app (𝟙_ (E.Cat H))) ≫
      (E.resCompIso hKH le_top).hom.app (E.orbitSpectrum H)

/-- Spanier–Whitehead duality transposition `(G/K_+ ⟶ G/H_+) ≃ (G/H_+ ⟶ G/K_+)`. -/
def orbitDualEquiv (H K : Subgroup G) :
    (E.orbitSpectrum K ⟶ E.orbitSpectrum H) ≃ (E.orbitSpectrum H ⟶ E.orbitSpectrum K) :=
  (Iso.homCongr (Iso.refl _) (ρ_ (E.orbitSpectrum H)).symm).trans
    ((E.swSelfDualityHomEquiv H _ _).symm.trans
      ((Iso.homCongr (β_ (E.orbitSpectrum H) (E.orbitSpectrum K)) (Iso.refl _)).trans
        ((E.swSelfDualityHomEquiv K _ _).trans
          (Iso.homCongr (Iso.refl _) (ρ_ (E.orbitSpectrum K))))))

/-- Wirthmüller–Adams transfer morphism `G/H_+ ⟶ G/K_+` dual to `orbitProj hKH`. -/
noncomputable def wirthmullerTransfer {K H : Subgroup G} (hKH : K ≤ H) :
    E.orbitSpectrum H ⟶ E.orbitSpectrum K :=
  E.orbitDualEquiv H K (E.orbitProj hKH)

/-- Unfolding formula for `wirthmullerTransfer`. -/
theorem wirthmullerTransfer_def {K H : Subgroup G} (hKH : K ≤ H) :
    E.wirthmullerTransfer hKH = E.orbitDualEquiv H K (E.orbitProj hKH) := by
  unfold wirthmullerTransfer; rfl

/-- Mackey restriction homomorphism `(G/H_+ ⟶ Z) →+ (G/K_+ ⟶ Z)` for `K ≤ H`. -/
noncomputable def mackeyRes {K H : Subgroup G} (hKH : K ≤ H) (Z : E.Cat ⊤) :
    (E.orbitSpectrum H ⟶ Z) →+ (E.orbitSpectrum K ⟶ Z) :=
  AddMonoidHom.mk' (fun f ↦ E.orbitProj hKH ≫ f) fun _ _ ↦ by simp

/-- Application formula for `mackeyRes`. -/
theorem mackeyRes_apply {K H : Subgroup G} (hKH : K ≤ H) (Z : E.Cat ⊤)
    (x : E.orbitSpectrum H ⟶ Z) :
    E.mackeyRes hKH Z x = E.orbitProj hKH ≫ x := by
  unfold mackeyRes; rfl

/-- Mackey transfer homomorphism `(G/K_+ ⟶ Z) →+ (G/H_+ ⟶ Z)` for `K ≤ H`. -/
noncomputable def mackeyTransfer {K H : Subgroup G} (hKH : K ≤ H) (Z : E.Cat ⊤) :
    (E.orbitSpectrum K ⟶ Z) →+ (E.orbitSpectrum H ⟶ Z) :=
  AddMonoidHom.mk' (fun g ↦ E.wirthmullerTransfer hKH ≫ g) fun _ _ ↦ by simp

/-- Application formula for `mackeyTransfer`. -/
theorem mackeyTransfer_apply {K H : Subgroup G} (hKH : K ≤ H) (Z : E.Cat ⊤)
    (y : E.orbitSpectrum K ⟶ Z) :
    E.mackeyTransfer hKH Z y = E.wirthmullerTransfer hKH ≫ y := by
  unfold mackeyTransfer; rfl

end EquivariantStableCategory

/-! ### 3. Subgroup Families, Isotropy Separation, and Geometric Fixed Points -/

section SubgroupFamilies

open scoped Pointwise

/-- The family `𝒫_H = {K ≤ G | ¬ H ≤_G K}` of subgroups not containing a conjugate of `H`. -/
def properSubconjugateFamily (G : Type u) [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K : Subgroup G | ¬ OrbitType.mk H ≤ OrbitType.mk K}

/-- Unfolding lemma for `properSubconjugateFamily`. -/
theorem properSubconjugateFamily_def (G : Type u) [Group G] (H : Subgroup G) :
    properSubconjugateFamily G H = {K : Subgroup G | ¬ OrbitType.mk H ≤ OrbitType.mk K} := by
  unfold properSubconjugateFamily; rfl

/-- Membership characterization for `properSubconjugateFamily`. -/
@[simp, grind =]
theorem mem_properSubconjugateFamily_iff (G : Type u) [Group G] (H K : Subgroup G) :
    K ∈ properSubconjugateFamily G H ↔ ¬ OrbitType.mk H ≤ OrbitType.mk K := Iff.rfl

/-- For the trivial subgroup `⊥`, `properSubconjugateFamily G ⊥` is empty. -/
@[simp]
theorem properSubconjugateFamily_bot (G : Type u) [Group G] :
    properSubconjugateFamily G (⊥ : Subgroup G) = ∅ := by
  ext K; simp [OrbitType.bot_def.symm]

private lemma subgroup_map_conj_eq_smul {G : Type u} [Group G] (g : G) (K : Subgroup G) :
    Subgroup.map (MulAut.conj g).toMonoidHom K = MulAut.conj g • K := by
  ext x; rw [Subgroup.mem_map, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩; simpa [MulAut.smul_def, mul_assoc] using hy
  · intro hx; exact ⟨g⁻¹ * x * g, by simpa [MulAut.smul_def] using hx, by simp [mul_assoc]⟩

private lemma conj_smul_le_bot_eq {G : Type u} [Group G] {g : G} {H : Subgroup G}
    (hg : MulAut.conj g • H ≤ ⊥) : H = ⊥ := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ H.one_mem⟩
  have hx' : MulAut.conj g x ∈ MulAut.conj g • H := by
    rw [← subgroup_map_conj_eq_smul]; exact Subgroup.mem_map.mpr ⟨x, hx, rfl⟩
  exact Subgroup.mem_bot.mpr ((MulAut.conj g).injective
    ((Subgroup.mem_bot.mp (hg hx')).trans (map_one _).symm))

/-- For every nontrivial `H ≠ ⊥`, `properSubconjugateFamily G H` is a
`PaperLib.ClassifyingSpace.IsSubgroupFamily`. -/
theorem isSubgroupFamily_properSubconjugateFamily {G : Type u} [Group G] {H : Subgroup G}
    (hH : H ≠ ⊥) :
    PaperLib.ClassifyingSpace.IsSubgroupFamily (properSubconjugateFamily G H) := by
  refine (PaperLib.ClassifyingSpace.isSubgroupFamily_iff _).mpr
    ⟨⟨⊥, fun hle ↦ ?_⟩, fun {K₁ K₂} hK₁ hK₂ hle ↦
        hK₁ (hle.trans (OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hK₂⟩)),
      fun g {K} hK ↦ by
        rw [mem_properSubconjugateFamily_iff, subgroup_map_conj_eq_smul, OrbitType.mk_conj_smul]
        exact hK⟩
  rw [← OrbitType.bot_def] at hle
  obtain ⟨_, hg⟩ := OrbitType.mk_le_mk_iff.mp hle
  exact hH (conj_smul_le_bot_eq hg)

/-- Downward subconjugacy closure `closureBelowFamily H = {K ≤ G | K ≤_G H}`. -/
def closureBelowFamily {G : Type u} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  {K : Subgroup G | OrbitType.mk K ≤ OrbitType.mk H}

/-- Unfolding lemma for `closureBelowFamily`. -/
theorem closureBelowFamily_def {G : Type u} [Group G] (H : Subgroup G) :
    closureBelowFamily H = {K : Subgroup G | OrbitType.mk K ≤ OrbitType.mk H} := by
  unfold closureBelowFamily; rfl

/-- Membership characterization for `closureBelowFamily`. -/
@[simp, grind =]
theorem mem_closureBelowFamily_iff {G : Type u} [Group G] (H K : Subgroup G) :
    K ∈ closureBelowFamily H ↔ OrbitType.mk K ≤ OrbitType.mk H := Iff.rfl

/-- For every `H : Subgroup G`, `closureBelowFamily H` is a
`PaperLib.ClassifyingSpace.IsSubgroupFamily`. -/
theorem isSubgroupFamily_closureBelowFamily {G : Type u} [Group G] (H : Subgroup G) :
    PaperLib.ClassifyingSpace.IsSubgroupFamily (closureBelowFamily H) :=
  (PaperLib.ClassifyingSpace.isSubgroupFamily_iff _).mpr
    ⟨⟨⊥, by rw [mem_closureBelowFamily_iff, ← OrbitType.bot_def]; exact bot_le⟩,
      fun {K₁ _} hK₁ hK₂ ↦ (OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hK₂⟩).trans
        ((mem_closureBelowFamily_iff H K₁).mp hK₁),
      fun g {K} hK ↦ by
        rw [mem_closureBelowFamily_iff, subgroup_map_conj_eq_smul, OrbitType.mk_conj_smul]
        exact hK⟩

/-- `closureBelowFamily ⊥` coincides with
`PaperLib.ClassifyingSpace.trivialSubgroupFamily G`. -/
@[simp]
theorem closureBelowFamily_bot (G : Type u) [Group G] :
    closureBelowFamily (⊥ : Subgroup G) = PaperLib.ClassifyingSpace.trivialSubgroupFamily G := by
  ext K; rw [mem_closureBelowFamily_iff, PaperLib.ClassifyingSpace.mem_trivialSubgroupFamily_iff,
    OrbitType.mk_le_mk_iff]
  exact ⟨fun ⟨_, hg⟩ ↦ conj_smul_le_bot_eq hg, fun h ↦ h ▸ ⟨1, by simp⟩⟩

/-- `closureBelowFamily ⊤` is the full family `Set.univ`. -/
@[simp]
theorem closureBelowFamily_top (G : Type u) [Group G] :
    closureBelowFamily (⊤ : Subgroup G) = Set.univ := by
  ext K; simp [← OrbitType.top_def]

/-- `(closureBelowFamily H) \ (properSubconjugateFamily G H)` is the conjugacy class of `H`. -/
theorem closureBelowFamily_sdiff_properSubconjugateFamily {G : Type u} [Group G] [Finite G]
    (H : Subgroup G) :
    closureBelowFamily H \ properSubconjugateFamily G H =
      {K : Subgroup G | OrbitType.mk K = OrbitType.mk H} := by
  ext K; simp only [Set.mem_sdiff, mem_closureBelowFamily_iff, mem_properSubconjugateFamily_iff,
    not_not, Set.mem_ofPred_eq]
  exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩

/-- When `H ≠ ⊥`,
`PaperLib.ClassifyingSpace.trivialSubgroupFamily G ⊆ properSubconjugateFamily G H`. -/
theorem trivialSubgroupFamily_subset_properSubconjugateFamily {G : Type u} [Group G]
    {H : Subgroup G} (hH : H ≠ ⊥) :
    PaperLib.ClassifyingSpace.trivialSubgroupFamily G ⊆ properSubconjugateFamily G H := fun K hK ↦
  (PaperLib.ClassifyingSpace.mem_trivialSubgroupFamily_iff K).mp hK ▸
    (isSubgroupFamily_properSubconjugateFamily hH).bot_mem

/-- For prime-order `G`,
`properSubconjugateFamily G ⊤ = PaperLib.ClassifyingSpace.trivialSubgroupFamily G`. -/
theorem properSubconjugateFamily_top_eq_trivialSubgroupFamily_of_prime_card {G : Type u}
    [Group G] [Finite G] (hp : Nat.Prime (Nat.card G)) :
    properSubconjugateFamily G ⊤ = PaperLib.ClassifyingSpace.trivialSubgroupFamily G := by
  have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hp.one_lt
  ext K; rw [mem_properSubconjugateFamily_iff,
    PaperLib.ClassifyingSpace.mem_trivialSubgroupFamily_iff, ← OrbitType.top_def]
  refine ⟨fun hnot ↦ ?_, fun hK ↦ ?_⟩
  · rcases hp.eq_one_or_self_of_dvd (Nat.card K) (Subgroup.card_subgroup_dvd_card K) with h1 | hc
    · exact Subgroup.card_eq_one.mp h1
    · exfalso; apply hnot; rw [Subgroup.eq_top_of_card_eq K hc, OrbitType.top_def]
  · rw [hK]; exact not_le_of_gt <| by
      rw [← OrbitType.bot_def]
      exact lt_of_le_of_ne bot_le fun h ↦
        Subgroup.not_isConjugate_bot_top (G := G) (OrbitType.mk_eq_mk_iff.mp h)

end SubgroupFamilies

/-- An **`EquivariantFixedCategory`** extends `EquivariantStableCategory` with isotropy-family
idempotent functors `eFam` (`Eℱ_+ ∧ -`) and `eTildeFam` (`Ẽℱ ∧ -`), categorical and geometric
fixed-point functors `catFixed` (`F^H`) and `geomFixed` (`Φ^H`), suspension spectra `suspSpectrum`,
and the Borel/Tate comparison functors `homotopyFixed` and `tateFixed`. -/
structure EquivariantFixedCategory (G : Type u) [Group G] [Finite G]
    extends EquivariantStableCategory.{v, u, w} G where
  /-- Isotropy-family colocalization endofunctor `Eℱ_+ ∧ - : Cat ⊤ ⥤ Cat ⊤`. -/
  eFam : Set (Subgroup G) → Cat ⊤ ⥤ Cat ⊤
  [eFamAdditive : ∀ ℱ : Set (Subgroup G), (eFam ℱ).Additive]
  [eFamCommShift : ∀ ℱ : Set (Subgroup G), (eFam ℱ).CommShift ℤ]
  [eFamTriangulated : ∀ ℱ : Set (Subgroup G), (eFam ℱ).IsTriangulated]
  /-- Isotropy-family localization endofunctor `Ẽℱ ∧ - : Cat ⊤ ⥤ Cat ⊤`. -/
  eTildeFam : Set (Subgroup G) → Cat ⊤ ⥤ Cat ⊤
  [eTildeAdditive : ∀ ℱ : Set (Subgroup G), (eTildeFam ℱ).Additive]
  [eTildeLaxMonoidal : ∀ ℱ : Set (Subgroup G), (eTildeFam ℱ).LaxMonoidal]
  /-- Non-unital strong monoidality: `μ : (Ẽℱ ∧ X) ⊗ (Ẽℱ ∧ Y) ⟶ Ẽℱ ∧ (X ⊗ Y)` is an iso. -/
  eTilde_isIso_μ : ∀ (ℱ : Set (Subgroup G)) (X Y : Cat ⊤),
    IsIso (Functor.LaxMonoidal.μ (eTildeFam ℱ) X Y)
  [eTildeCommShift : ∀ ℱ : Set (Subgroup G), (eTildeFam ℱ).CommShift ℤ]
  [eTildeTriangulated : ∀ ℱ : Set (Subgroup G), (eTildeFam ℱ).IsTriangulated]
  /-- Isotropy inclusion `Eℱ_+ ∧ X ⟶ X`. -/
  eFamIncl : ∀ ℱ : Set (Subgroup G), eFam ℱ ⟶ 𝟭 (Cat ⊤)
  /-- Isotropy projection `X ⟶ Ẽℱ ∧ X`. -/
  eTildeProj : ∀ ℱ : Set (Subgroup G), 𝟭 (Cat ⊤) ⟶ eTildeFam ℱ
  /-- Connecting transformation `Ẽℱ ∧ X ⟶ (Eℱ_+ ∧ X)[1]`. -/
  isotropyDelta : ∀ ℱ : Set (Subgroup G), eTildeFam ℱ ⟶ eFam ℱ ⋙ shiftFunctor (Cat ⊤) (1 : ℤ)
  /-- Isotropy-separation triangle `Eℱ_+ ∧ X ⟶ X ⟶ Ẽℱ ∧ X ⟶ (Eℱ_+ ∧ X)[1]` is distinguished. -/
  isotropy_distinguished : ∀ (ℱ : Set (Subgroup G)) (X : Cat ⊤),
    Triangle.mk ((eFamIncl ℱ).app X) ((eTildeProj ℱ).app X) ((isotropyDelta ℱ).app X) ∈
      distTriang (Cat ⊤)
  /-- Annihilation of `Eℱ_+ ∧ X` by `Ẽℱ ∧ -`. -/
  isZero_eTildeFam_eFam : ∀ (ℱ : Set (Subgroup G)) (X : Cat ⊤),
    IsZero ((eTildeFam ℱ).obj ((eFam ℱ).obj X))
  /-- Orthogonality of `Ẽℱ ∧ X` against `ℱ`-torsion objects (`IsZero (Ẽℱ ∧ A)`). -/
  hom_eq_zero_of_isZero_eTildeFam : ∀ (ℱ : Set (Subgroup G)) {A X : Cat ⊤},
    IsZero ((eTildeFam ℱ).obj A) → ∀ f : A ⟶ (eTildeFam ℱ).obj X, f = 0
  /-- Monotonicity of `ℱ`-torsion classes under family inclusion `ℱ₁ ⊆ ℱ₂`. -/
  famTorsion_mono : ∀ {ℱ₁ ℱ₂ : Set (Subgroup G)}, ℱ₁ ⊆ ℱ₂ →
    ∀ {Z : Cat ⊤}, IsZero ((eTildeFam ℱ₁).obj Z) → IsZero ((eTildeFam ℱ₂).obj Z)
  /-- Empty family has vanishing colocalization: `E∅_+ ∧ X ≃ 0`. -/
  isZero_eFam_empty : ∀ X : Cat ⊤, IsZero ((eFam ∅).obj X)
  /-- Full family kills every object under `Ẽ(Set.univ)`. -/
  isZero_eTildeFam_univ : ∀ X : Cat ⊤, IsZero ((eTildeFam Set.univ).obj X)
  /-- Orbit spectra `G/K_+` with `K ∈ ℱ` are `ℱ`-torsion (`Ẽℱ ∧ G/K_+ ≃ 0`). -/
  eTildeFam_orbitSpectrum_isZero : ∀ {ℱ : Set (Subgroup G)} {K : Subgroup G},
    (ℱ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ) → K ∈ ℱ →
      IsZero ((eTildeFam ℱ).obj (toEquivariantStableCategory.orbitSpectrum K))
  /-- Categorical fixed-point functor `F^H : Cat ⊤ ⥤ Cat ⊥`. -/
  catFixed : Subgroup G → Cat ⊤ ⥤ Cat ⊥
  [catFixedAdditive : ∀ H : Subgroup G, (catFixed H).Additive]
  [catFixedCommShift : ∀ H : Subgroup G, (catFixed H).CommShift ℤ]
  [catFixedTriangulated : ∀ H : Subgroup G, (catFixed H).IsTriangulated]
  /-- Geometric fixed-point functor `Φ^H : Cat ⊤ ⥤ Cat ⊥`. -/
  geomFixed : Subgroup G → Cat ⊤ ⥤ Cat ⊥
  [geomFixedAdditive : ∀ H : Subgroup G, (geomFixed H).Additive]
  [geomFixedMonoidal : ∀ H : Subgroup G, (geomFixed H).Monoidal]
  [geomFixedCommShift : ∀ H : Subgroup G, (geomFixed H).CommShift ℤ]
  [geomFixedTriangulated : ∀ H : Subgroup G, (geomFixed H).IsTriangulated]
  /-- Defining identification `Φ^H ≅ (Ẽ𝒫_H ∧ -) ⋙ F^H`. -/
  geomFixedIso : ∀ H : Subgroup G,
    geomFixed H ≅ eTildeFam (properSubconjugateFamily G H) ⋙ catFixed H
  /-- Shift compatibility of `geomFixedIso`. -/
  geomFixedIso_commShift : ∀ H : Subgroup G, NatTrans.CommShift (geomFixedIso H).hom ℤ
  /-- Equivariant suspension spectrum `Σ^∞_+ Y : Cat ⊤` of a finite `G`-set `Y`. -/
  suspSpectrum : ∀ (Y : Type u) [MulAction G Y] [Finite Y], Cat ⊤
  /-- Geometric fixed points of suspension spectra: `Φ^H(Σ^∞_+ Y) ≅ Σ^∞_+ (Y^H)`. -/
  geomFixedSuspSpectrumIso : ∀ (H : Subgroup G) (Y : Type u) [MulAction G Y] [Finite Y],
    (geomFixed H).obj (suspSpectrum Y) ≅ ⨁ (fun _ : MulAction.fixedPoints H Y ↦ 𝟙_ (Cat ⊥))
  /-- Single-orbit adjacent quotient identification `Ẽℱ₁ ∧ Eℱ₂,+ ∧ - ≅ singleOrbitSlice o`. -/
  adjacentOrbitIso : ∀ {ℱ₁ ℱ₂ : Set (Subgroup G)} {o : OrbitType G}
    (_hsub : ℱ₁ ⊆ ℱ₂) (_hsdiff : ℱ₂ \ ℱ₁ = {K : Subgroup G | OrbitType.mk K = o})
    (_hℱ₁ : ℱ₁ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ₁)
    (_hℱ₂ : ℱ₂ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ₂),
    eTildeFam ℱ₁ ⋙ eFam ℱ₂ ≅
      eTildeFam (properSubconjugateFamily G o.out) ⋙ eFam (closureBelowFamily o.out)
  /-- Splitting of single-orbit steps on categorical fixed points of `Σ^∞_+ Y`. -/
  suspSpectrum_orbitStep_split : ∀ (Y : Type u) [MulAction G Y] [Finite Y]
    {ℱ₁ ℱ₂ : Set (Subgroup G)} {o : OrbitType G},
    ℱ₁ ⊆ ℱ₂ → ℱ₂ \ ℱ₁ = {K : Subgroup G | OrbitType.mk K = o} →
    (ℱ₁ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ₁) →
    (ℱ₂ = ∅ ∨ PaperLib.ClassifyingSpace.IsSubgroupFamily ℱ₂) →
    ∀ f : (eFam ℱ₁).obj (suspSpectrum Y) ⟶ (eFam ℱ₂).obj (suspSpectrum Y),
      f ≫ (eFamIncl ℱ₂).app (suspSpectrum Y) = (eFamIncl ℱ₁).app (suspSpectrum Y) →
      IsSplitMono ((catFixed ⊤).map f)
  /-- Homotopy fixed-point functor `(-)^{hG} : Cat ⊤ ⥤ Cat ⊥`. -/
  homotopyFixed : Cat ⊤ ⥤ Cat ⊥
  [homotopyFixedAdditive : homotopyFixed.Additive]
  [homotopyFixedCommShift : homotopyFixed.CommShift ℤ]
  [homotopyFixedTriangulated : homotopyFixed.IsTriangulated]
  /-- Tate construction `(-)^{tG} : Cat ⊤ ⥤ Cat ⊥`. -/
  tateFixed : Cat ⊤ ⥤ Cat ⊥
  [tateFixedAdditive : tateFixed.Additive]
  [tateFixedCommShift : tateFixed.CommShift ℤ]
  [tateFixedTriangulated : tateFixed.IsTriangulated]
  /-- Tate norm transformation `X_{hG} = F^⊤(EG_+ ∧ X) ⟶ X^{hG}`. -/
  tateNorm :
    eFam (PaperLib.ClassifyingSpace.trivialSubgroupFamily G) ⋙ catFixed ⊤ ⟶ homotopyFixed
  /-- Projection `X^{hG} ⟶ X^{tG}`. -/
  tateProj : homotopyFixed ⟶ tateFixed
  /-- Connecting transformation `X^{tG} ⟶ X_{hG}[1]`. -/
  tateDelta : tateFixed ⟶
    (eFam (PaperLib.ClassifyingSpace.trivialSubgroupFamily G) ⋙ catFixed ⊤) ⋙
      shiftFunctor (Cat ⊥) (1 : ℤ)
  /-- Exact norm–Tate distinguished triangle `X_{hG} ⟶ X^{hG} ⟶ X^{tG} ⟶ X_{hG}[1]`. -/
  tate_distinguished : ∀ X : Cat ⊤,
    Triangle.mk (tateNorm.app X) (tateProj.app X) (tateDelta.app X) ∈ distTriang (Cat ⊥)
  /-- Borel comparison transformation `F^⊤(X) ⟶ X^{hG}`. -/
  catToHomotopyFixed : catFixed ⊤ ⟶ homotopyFixed
  /-- Tate comparison transformation `F^⊤(ẼG ∧ X) ⟶ X^{tG}`. -/
  geomTrivToTate :
    eTildeFam (PaperLib.ClassifyingSpace.trivialSubgroupFamily G) ⋙ catFixed ⊤ ⟶ tateFixed
  /-- Compatibility of `catToHomotopyFixed` with the Tate norm map. -/
  tate_comm_norm : ∀ X : Cat ⊤,
    (catFixed ⊤).map ((eFamIncl (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X) ≫
      catToHomotopyFixed.app X = tateNorm.app X
  /-- Commutativity of the Tate comparison square `(ẼG ∧ X)^G ← X^G → X^{hG} → X^{tG}`. -/
  tate_comm_proj : ∀ X : Cat ⊤,
    (catFixed ⊤).map ((eTildeProj (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X) ≫
      geomTrivToTate.app X = catToHomotopyFixed.app X ≫ tateProj.app X
  /-- Connecting-map coherence for the Tate comparison triangle morphism. -/
  tate_comm_delta : ∀ X : Cat ⊤,
    geomTrivToTate.app X ≫ tateDelta.app X =
      (catFixed ⊤).map
          ((isotropyDelta (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X) ≫
        ((catFixed ⊤).commShiftIso (1 : ℤ)).hom.app
          ((eFam (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).obj X)

attribute [instance] EquivariantFixedCategory.eFamAdditive
  EquivariantFixedCategory.eFamCommShift EquivariantFixedCategory.eFamTriangulated
  EquivariantFixedCategory.eTildeAdditive EquivariantFixedCategory.eTildeLaxMonoidal
  EquivariantFixedCategory.eTilde_isIso_μ EquivariantFixedCategory.eTildeCommShift
  EquivariantFixedCategory.eTildeTriangulated EquivariantFixedCategory.catFixedAdditive
  EquivariantFixedCategory.catFixedCommShift EquivariantFixedCategory.catFixedTriangulated
  EquivariantFixedCategory.geomFixedAdditive EquivariantFixedCategory.geomFixedMonoidal
  EquivariantFixedCategory.geomFixedCommShift EquivariantFixedCategory.geomFixedTriangulated
  EquivariantFixedCategory.homotopyFixedAdditive EquivariantFixedCategory.homotopyFixedCommShift
  EquivariantFixedCategory.homotopyFixedTriangulated EquivariantFixedCategory.tateFixedAdditive
  EquivariantFixedCategory.tateFixedCommShift EquivariantFixedCategory.tateFixedTriangulated

namespace EquivariantFixedCategory

variable {G : Type u} [Group G] [Finite G] (E : EquivariantFixedCategory.{v, u, w} G)

/-- The `ℱ`-torsion object property `IsZero ((E.eTildeFam ℱ).obj Z)` in `E.Cat ⊤`. -/
@[expose] def famTorsion (ℱ : Set (Subgroup G)) : ObjectProperty (E.Cat ⊤) :=
  fun Z ↦ IsZero ((E.eTildeFam ℱ).obj Z)

/-- Characterization of `E.famTorsion ℱ Z`. -/
theorem famTorsion_iff (ℱ : Set (Subgroup G)) (Z : E.Cat ⊤) :
    E.famTorsion ℱ Z ↔ IsZero ((E.eTildeFam ℱ).obj Z) := Iff.rfl

/-- `E.famTorsion ℱ` is closed under isomorphisms. -/
instance instIsClosedUnderIsomorphismsFamTorsion (ℱ : Set (Subgroup G)) :
    (E.famTorsion ℱ).IsClosedUnderIsomorphisms where
  of_iso e hX := hX.of_iso ((E.eTildeFam ℱ).mapIso e).symm

section
open ZeroObject in
/-- `E.famTorsion ℱ` is a triangulated subcategory of `E.Cat ⊤`. -/
instance instIsTriangulatedFamTorsion (ℱ : Set (Subgroup G)) :
    (E.famTorsion ℱ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero _, (E.eTildeFam ℱ).map_isZero (isZero_zero _)⟩
  toIsStableUnderShift := ⟨fun n ↦ ⟨fun Z hZ ↦
    ((shiftFunctor _ n).map_isZero hZ).of_iso (((E.eTildeFam ℱ).commShiftIso n).app Z)⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ by
    have hT' := (E.eTildeFam ℱ).map_distinguished T hT
    have hz1 : IsZero (((E.eTildeFam ℱ).mapTriangle.obj T).obj₁) := h₁
    have hz3 : IsZero (((E.eTildeFam ℱ).mapTriangle.obj T).obj₃) := h₃
    exact (Triangle.isZero₂_iff _ hT').mpr ⟨hz1.eq_of_src _ _, hz3.eq_of_tgt _ _⟩
end

/-- Isotropy separation as a `BousfieldLocalization` on `E.Cat ⊤` killing `E.famTorsion ℱ`. -/
@[expose] def isotropyLocalization (ℱ : Set (Subgroup G)) :
    BousfieldLocalization (E.famTorsion ℱ) where
  coloc := E.eFam ℱ
  loc := E.eTildeFam ℱ
  ε := E.eFamIncl ℱ
  η := E.eTildeProj ℱ
  δ := E.isotropyDelta ℱ
  distinguished := E.isotropy_distinguished ℱ
  coloc_mem := E.isZero_eTildeFam_eFam ℱ
  loc_mem _ _ f hA := E.hom_eq_zero_of_isZero_eTildeFam ℱ hA f

/-- Colocalization functor of `E.isotropyLocalization ℱ`. -/
theorem isotropyLocalization_coloc (ℱ : Set (Subgroup G)) :
    (E.isotropyLocalization ℱ).coloc = E.eFam ℱ := rfl

/-- Localization functor of `E.isotropyLocalization ℱ`. -/
theorem isotropyLocalization_loc (ℱ : Set (Subgroup G)) :
    (E.isotropyLocalization ℱ).loc = E.eTildeFam ℱ := rfl

/-- Colocalization counit of `E.isotropyLocalization ℱ`. -/
theorem isotropyLocalization_ε (ℱ : Set (Subgroup G)) :
    (E.isotropyLocalization ℱ).ε = E.eFamIncl ℱ := rfl

/-- Single-orbit slice functor `Ẽ(𝒫_H) ∧ E(≤ H)_+ ∧ -` isolating the conjugacy class `(H)`. -/
@[expose] def singleOrbitSlice (H : Subgroup G) : E.Cat ⊤ ⥤ E.Cat ⊤ :=
  E.eTildeFam (properSubconjugateFamily G H) ⋙ E.eFam (closureBelowFamily H)

/-- Unfolding formula for `EquivariantFixedCategory.singleOrbitSlice`. -/
theorem singleOrbitSlice_def (H : Subgroup G) :
    E.singleOrbitSlice H =
      E.eTildeFam (properSubconjugateFamily G H) ⋙ E.eFam (closureBelowFamily H) := rfl

/-- Canonical `ℱ₁ ⊆ ℱ₂` colocalization transition `Eℱ₁,+ ∧ X ⟶ Eℱ₂,+ ∧ X`. -/
noncomputable def eFamTransition {ℱ₁ ℱ₂ : Set (Subgroup G)} (hℱ : ℱ₁ ⊆ ℱ₂) (X : E.Cat ⊤) :
    (E.eFam ℱ₁).obj X ⟶ (E.eFam ℱ₂).obj X :=
  ((E.isotropyLocalization ℱ₂).homEquivOfMem X
    (E.famTorsion_mono hℱ (E.isZero_eTildeFam_eFam ℱ₁ X))).symm ((E.eFamIncl ℱ₁).app X)

/-- Compatibility `eFamTransition E hℱ X ≫ (E.eFamIncl ℱ₂).app X = (E.eFamIncl ℱ₁).app X`. -/
@[simp, reassoc]
theorem eFamTransition_comp_eFamIncl {ℱ₁ ℱ₂ : Set (Subgroup G)} (hℱ : ℱ₁ ⊆ ℱ₂) (X : E.Cat ⊤) :
    E.eFamTransition hℱ X ≫ (E.eFamIncl ℱ₂).app X = (E.eFamIncl ℱ₁).app X :=
  (E.isotropyLocalization ℱ₂).homEquivOfMem_symm_comp_ε X _ _

/-- Canonical `ℱ₁ ⊆ ℱ₂` localization transition `Ẽℱ₁ ∧ X ⟶ Ẽℱ₂ ∧ X`. -/
noncomputable def eTildeTransition {ℱ₁ ℱ₂ : Set (Subgroup G)} (hℱ : ℱ₁ ⊆ ℱ₂) (X : E.Cat ⊤) :
    (E.eTildeFam ℱ₁).obj X ⟶ (E.eTildeFam ℱ₂).obj X :=
  BousfieldLocalization.transitionMap (E.isotropyLocalization ℱ₁)
    (E.isotropyLocalization ℱ₂) (fun _ hZ ↦ E.famTorsion_mono hℱ hZ) X

/-- Annihilation of `properSubconjugateFamily G H`-torsion objects under `Φ^H`. -/
theorem geomFixed_isZero_of_properTorsion (H : Subgroup G) {Z : E.Cat ⊤}
    (hZ : IsZero ((E.eTildeFam (properSubconjugateFamily G H)).obj Z)) :
    IsZero ((E.geomFixed H).obj Z) :=
  ((E.catFixed H).map_isZero hZ).of_iso ((E.geomFixedIso H).app Z)

/-- **Isotropy separation and geometric fixed-point exactness theorem**:
1. Isotropy separation forms a distinguished triangle and `BousfieldLocalization`;
2. `geomFixed H` preserves distinguished triangles, is strong symmetric monoidal, annihilates
   `properSubconjugateFamily G H`-torsion and proper orbit spectra `G/K_+` (`¬ H ≤_G K`),
   is idempotent on `Ẽ𝒫_H ∧ X`, and satisfies `Φ^H(Σ^∞_+ Z) ≅ Σ^∞_+ (Z^H)`. -/
theorem isotropySeparation_geometricFixed_exact (ℱ : Set (Subgroup G)) (H : Subgroup G)
    (X Y : E.Cat ⊤) (Z : Type u) [MulAction G Z] [Finite Z] :
    (Triangle.mk ((E.eFamIncl ℱ).app X) ((E.eTildeProj ℱ).app X)
        ((E.isotropyDelta ℱ).app X) ∈ distTriang (E.Cat ⊤)) ∧
      (∀ T ∈ distTriang (E.Cat ⊤), (E.geomFixed H).mapTriangle.obj T ∈ distTriang (E.Cat ⊥)) ∧
      IsZero ((E.geomFixed H).obj ((E.eFam (properSubconjugateFamily G H)).obj X)) ∧
      (∀ K ∈ properSubconjugateFamily G H, H ≠ ⊥ →
        IsZero ((E.geomFixed H).obj (E.toEquivariantStableCategory.orbitSpectrum K))) ∧
      IsIso ((E.geomFixed H).map ((E.eTildeProj (properSubconjugateFamily G H)).app X)) ∧
      Nonempty ((E.geomFixed H).obj (X ⊗ Y) ≅ (E.geomFixed H).obj X ⊗ (E.geomFixed H).obj Y) ∧
      Nonempty ((E.geomFixed H).obj (𝟙_ (E.Cat ⊤)) ≅ 𝟙_ (E.Cat ⊥)) ∧
      Nonempty ((E.geomFixed H).obj (E.suspSpectrum Z) ≅
        ⨁ (fun _ : MulAction.fixedPoints H Z ↦ 𝟙_ (E.Cat ⊥))) :=
  ⟨E.isotropy_distinguished ℱ X, fun T hT ↦ (E.geomFixed H).map_distinguished T hT,
    E.geomFixed_isZero_of_properTorsion H (E.isZero_eTildeFam_eFam _ X),
    fun _K hK hH ↦ E.geomFixed_isZero_of_properTorsion H
      (E.eTildeFam_orbitSpectrum_isZero (Or.inr (isSubgroupFamily_properSubconjugateFamily hH)) hK),
    (Triangle.isZero₁_iff_isIso₂ _ ((E.geomFixed H).map_distinguished _
      (E.isotropy_distinguished (properSubconjugateFamily G H) X))).mp
      (E.geomFixed_isZero_of_properTorsion H (E.isZero_eTildeFam_eFam _ X)),
    ⟨(Functor.Monoidal.μIso (E.geomFixed H) X Y).symm⟩,
    ⟨(Functor.Monoidal.εIso (E.geomFixed H)).symm⟩, ⟨E.geomFixedSuspSpectrumIso H Z⟩⟩

section TateComparison

/-- Canonical comparison transformation `catToGeomFixed H : F^H ⟶ Φ^H` induced by
`X ⟶ Ẽ𝒫_H ∧ X` composed with `Φ^H ≅ (Ẽ𝒫_H ∧ -) ⋙ F^H`. -/
noncomputable def catToGeomFixed (H : Subgroup G) : E.catFixed H ⟶ E.geomFixed H :=
  Functor.whiskerRight (E.eTildeProj (properSubconjugateFamily G H)) (E.catFixed H) ≫
    (E.geomFixedIso H).inv

/-- Component formula for `catToGeomFixed`. -/
theorem catToGeomFixed_app (H : Subgroup G) (X : E.Cat ⊤) :
    (E.catToGeomFixed H).app X =
      (E.catFixed H).map ((E.eTildeProj (properSubconjugateFamily G H)).app X) ≫
        (E.geomFixedIso H).inv.app X := by unfold catToGeomFixed; rfl

/-- Postcomposing `catToGeomFixed H` with `(geomFixedIso H).hom` recovers
`F^H(X ⟶ Ẽ𝒫_H ∧ X)`. -/
@[simp] theorem catToGeomFixed_comp_geomFixedIso_hom (H : Subgroup G) (X : E.Cat ⊤) :
    (E.catToGeomFixed H).app X ≫ (E.geomFixedIso H).hom.app X =
      (E.catFixed H).map ((E.eTildeProj (properSubconjugateFamily G H)).app X) := by
  rw [E.catToGeomFixed_app, Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
  erw [Category.comp_id]

/-- Exact fiber triangle `(E𝒫_{H,+} ∧ X)^H ⟶ F^H(X) ⟶ Φ^H(X) ⟶ (E𝒫_{H,+} ∧ X)^H[1]`. -/
theorem catToGeomFixed_fiber_distTriang (H : Subgroup G) (X : E.Cat ⊤) :
    Triangle.mk ((E.catFixed H).map ((E.eFamIncl (properSubconjugateFamily G H)).app X))
      ((E.catToGeomFixed H).app X) ((E.geomFixedIso H).hom.app X ≫
        (E.catFixed H).map ((E.isotropyDelta (properSubconjugateFamily G H)).app X) ≫
        ((E.catFixed H).commShiftIso (1 : ℤ)).hom.app
          ((E.eFam (properSubconjugateFamily G H)).obj X)) ∈ distTriang (E.Cat ⊥) := by
  have hT := (E.catFixed H).map_distinguished _
    (E.isotropy_distinguished (properSubconjugateFamily G H) X)
  let e₃ := (E.geomFixedIso H).app X
  exact isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e₃
    (by simp) (by rw [E.catToGeomFixed_app]; dsimp [e₃]; simp [Category.assoc])
    (by dsimp [e₃, Functor.mapTriangle]; simp))

/-- `catToGeomFixed H` is an isomorphism whenever `X` is `𝒫_H`-local
(`E𝒫_{H,+} ∧ X ≃ 0`). -/
theorem isIso_catToGeomFixed_of_isZero_eFam (H : Subgroup G) {X : E.Cat ⊤}
    (hX : IsZero ((E.eFam (properSubconjugateFamily G H)).obj X)) :
    IsIso ((E.catToGeomFixed H).app X) :=
  (Triangle.isZero₁_iff_isIso₂ _ (E.catToGeomFixed_fiber_distTriang H X)).mp
    ((E.catFixed H).map_isZero hX)

/-- `catToGeomFixed H` vanishes on `𝒫_H`-torsion objects (`IsZero (Ẽ𝒫_H ∧ X)`). -/
theorem catToGeomFixed_eq_zero_of_properTorsion (H : Subgroup G) {X : E.Cat ⊤}
    (hX : IsZero ((E.eTildeFam (properSubconjugateFamily G H)).obj X)) :
    (E.catToGeomFixed H).app X = 0 := (E.geomFixed_isZero_of_properTorsion H hX).eq_of_tgt _ _

/-- **Tate comparison diagram morphism** from the `trivialSubgroupFamily G`-isotropy triangle on
`F^⊤(X)` to the norm–Tate distinguished triangle `X_{hG} ⟶ X^{hG} ⟶ X^{tG} ⟶ X_{hG}[1]`. -/
noncomputable def tateComparisonTriangleHom (X : E.Cat ⊤) :
    Triangle.mk
        ((E.catFixed ⊤).map
          ((E.eFamIncl (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X))
        ((E.catFixed ⊤).map
          ((E.eTildeProj (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X))
        ((E.catFixed ⊤).map
            ((E.isotropyDelta (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X) ≫
          ((E.catFixed ⊤).commShiftIso (1 : ℤ)).hom.app
            ((E.eFam (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).obj X)) ⟶
      Triangle.mk (E.tateNorm.app X) (E.tateProj.app X) (E.tateDelta.app X) where
  hom₁ := 𝟙 _; hom₂ := E.catToHomotopyFixed.app X; hom₃ := E.geomTrivToTate.app X
  comm₁ := by rw [Category.id_comp]; exact E.tate_comm_norm X
  comm₂ := E.tate_comm_proj X
  comm₃ := by erw [(shiftFunctor (E.Cat ⊥) (1 : ℤ)).map_id, Category.comp_id]
              exact (E.tate_comm_delta X).symm

/-- First component of `tateComparisonTriangleHom X`. -/
@[simp] theorem tateComparisonTriangleHom_hom₁ (X : E.Cat ⊤) :
    (E.tateComparisonTriangleHom X).hom₁ = 𝟙 _ := by unfold tateComparisonTriangleHom; rfl

/-- Second component of `tateComparisonTriangleHom X`. -/
@[simp] theorem tateComparisonTriangleHom_hom₂ (X : E.Cat ⊤) :
    (E.tateComparisonTriangleHom X).hom₂ = E.catToHomotopyFixed.app X := by
  unfold tateComparisonTriangleHom; rfl

/-- Third component of `tateComparisonTriangleHom X`. -/
@[simp] theorem tateComparisonTriangleHom_hom₃ (X : E.Cat ⊤) :
    (E.tateComparisonTriangleHom X).hom₃ = E.geomTrivToTate.app X := by
  unfold tateComparisonTriangleHom; rfl

/-- **Geometric-vs-categorical fixed-point and Tate comparison theorem**:
1. Canonical fiber triangle `(E𝒫_{H,+} ∧ X)^H ⟶ F^H(X) ⟶ Φ^H(X) ⟶ (E𝒫_{H,+} ∧ X)^H[1]`;
2. `F^H(X) ⟶ Φ^H(X)` is an iso on `𝒫_H`-local spectra and zero on `𝒫_H`-torsion (including
   `G/K_+` for `K ∈ 𝒫_H`);
3. Commutative Tate comparison morphism `(EG_+ ∧ X)^G → X^G → (ẼG ∧ X)^G` into
   `X_{hG} → X^{hG} → X^{tG}`, identifying `(ẼG ∧ X)^G ≅ Φ^G(X)` and
   `(EG_+ ∧ X)^G ≅ (E𝒫_⊤,+ ∧ X)^G` whenever
   `properSubconjugateFamily G ⊤ = PaperLib.ClassifyingSpace.trivialSubgroupFamily G`
   (e.g., `|G|` prime). -/
theorem geometricVsCategorical_tateComparison (H : Subgroup G) (X : E.Cat ⊤) :
    (Triangle.mk ((E.catFixed H).map ((E.eFamIncl (properSubconjugateFamily G H)).app X))
        ((E.catToGeomFixed H).app X) ((E.geomFixedIso H).hom.app X ≫
          (E.catFixed H).map ((E.isotropyDelta (properSubconjugateFamily G H)).app X) ≫
          ((E.catFixed H).commShiftIso (1 : ℤ)).hom.app
            ((E.eFam (properSubconjugateFamily G H)).obj X)) ∈ distTriang (E.Cat ⊥)) ∧
      (IsZero ((E.eFam (properSubconjugateFamily G H)).obj X) →
        IsIso ((E.catToGeomFixed H).app X)) ∧
      (∀ K ∈ properSubconjugateFamily G H, H ≠ ⊥ →
        (E.catToGeomFixed H).app (E.toEquivariantStableCategory.orbitSpectrum K) = 0) ∧
      ((E.catFixed ⊤).map
          ((E.eTildeProj (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X) ≫
          E.geomTrivToTate.app X = E.catToHomotopyFixed.app X ≫ E.tateProj.app X) ∧
      (Nat.Prime (Nat.card G) →
        ∃ e : (E.geomFixed ⊤).obj X ≅
            (E.catFixed ⊤).obj
              ((E.eTildeFam (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).obj X),
          (E.catToGeomFixed ⊤).app X ≫ e.hom ≫ E.geomTrivToTate.app X =
            E.catToHomotopyFixed.app X ≫ E.tateProj.app X) := by
  refine ⟨E.catToGeomFixed_fiber_distTriang H X,
    fun h0 ↦ E.isIso_catToGeomFixed_of_isZero_eFam H h0,
    fun K hK hH ↦ E.catToGeomFixed_eq_zero_of_properTorsion H
      (E.eTildeFam_orbitSpectrum_isZero (Or.inr (isSubgroupFamily_properSubconjugateFamily hH)) hK),
    E.tate_comm_proj X, fun hp ↦ ?_⟩
  have hfam := properSubconjugateFamily_top_eq_trivialSubgroupFamily_of_prime_card hp
  let e := (E.geomFixedIso ⊤).app X ≪≫
    eqToIso (congrArg (fun ℱ ↦ (E.catFixed ⊤).obj ((E.eTildeFam ℱ).obj X)) hfam)
  refine ⟨e, ?_⟩
  have heq : (E.catToGeomFixed ⊤).app X ≫ e.hom =
      (E.catFixed ⊤).map
        ((E.eTildeProj (PaperLib.ClassifyingSpace.trivialSubgroupFamily G)).app X) := by
    rw [E.catToGeomFixed_app]; dsimp [e]; simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
    have heq' : ∀ (ℱ₁ ℱ₂ : Set (Subgroup G)) (h : ℱ₁ = ℱ₂),
        (E.catFixed ⊤).map ((E.eTildeProj ℱ₁).app X) ≫
          (eqToIso (congrArg (fun ℱ ↦ (E.catFixed ⊤).obj ((E.eTildeFam ℱ).obj X)) h)).hom =
        (E.catFixed ⊤).map ((E.eTildeProj ℱ₂).app X) := by rintro _ _ rfl; simp
    exact heq' _ _ hfam
  rw [← Category.assoc, heq, E.tate_comm_proj X]

end TateComparison

end EquivariantFixedCategory

namespace EquivariantStableCategory
variable {G : Type u} [Group G] [Finite G] (E : EquivariantStableCategory.{v, u, w} G)

/-- **Wirthmüller isomorphism, Spanier–Whitehead self-duality, Adams transfer ambidexterity, and
Mackey restriction/transfer duality** for an `EquivariantStableCategory`. -/
theorem wirthmullerIso_indCoind_mackeyDual {K H : Subgroup G} (hKH : K ≤ H) (Z W : E.Cat ⊤) :
    (∀ (X : E.Cat K) (Y : E.Cat H), Function.Bijective (E.indHomEquiv hKH X Y)) ∧
      (∀ (Y : E.Cat H) (X : E.Cat K), Function.Bijective (E.adamsTransferEquiv hKH Y X)) ∧
      Function.Bijective (E.swSelfDualityHomEquiv H Z W) ∧
      (∀ (f : Z ⟶ W) (x : E.orbitSpectrum H ⟶ Z),
        E.mackeyRes hKH Z x ≫ f = E.mackeyRes hKH W (x ≫ f)) ∧
      (∀ (f : Z ⟶ W) (y : E.orbitSpectrum K ⟶ Z),
        E.mackeyTransfer hKH Z y ≫ f = E.mackeyTransfer hKH W (y ≫ f)) ∧
      E.wirthmullerTransfer hKH = E.orbitDualEquiv H K (E.orbitProj hKH) :=
  ⟨fun X Y ↦ (E.indHomEquiv hKH X Y).bijective, fun Y X ↦ (E.adamsTransferEquiv hKH Y X).bijective,
    (E.swSelfDualityHomEquiv H Z W).bijective,
    fun _ _ ↦ by rw [E.mackeyRes_apply, E.mackeyRes_apply, Category.assoc],
    fun _ _ ↦ by rw [E.mackeyTransfer_apply, E.mackeyTransfer_apply, Category.assoc],
    E.wirthmullerTransfer_def hKH⟩

end EquivariantStableCategory

end PaperLib.AlgebraicTopology.Spectra.GenuineFixedTomDieck
