module

public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.DvrLattice
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.BlockExtension
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.GmaAlgebra
public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.ReducibilityIdeal
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Fractional-Submodule GMA Orders and the Cohomological Bridge to `groupCohomology.H1`

Under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), this module bridges the
generalized matrix algebra (GMA) reducibility-ideal formalism of Bellaïche and Chenevier with
representation-theoretic character cocycles (`CharExtOneSpace`), Mathlib's low-degree group
cohomology (`groupCohomology.H1`), fractional matrix orders in $M_2(K)$, and DVR lattice rescaling:

1. **Cohomological Bridge from GMA Reducibility Ideals to `CharExtOneSpace` and `H¹`**:
   We identify `IsTwistedCocycle` with membership in `CharExtCocycle`, construct canonical
   $k$-linear equivalences `twistedToCharExtCocycle`, `charExtOneEquivCharExtOneSpace`, and
   `charExtOneEquivGroupH1`, prove injectivity of `gmaDualToCharExtOneSpace` and
   `gmaDualToGroupH1` (Bellaïche–Chenevier Theorem 1.5.5 in `groupCohomology.H1` form), and deduce
   the **Multiplicity-One Cyclic Off-Diagonal Corollary** (`gma_multiplicity_one_cyclic_offDiag`)
   together with the cohomological vanishing obstruction (`gma_subsingleton_h1_obstruction`).
2. **Fractional-Submodule GMA Orders in $M_2(K)$ and DVR Lattice-Scaling Invariance**:
   For fractional $R$-submodules $B, C \subseteq K$ satisfying `IsIntegralFractionalPair R B C`
   ($B \cdot C \subseteq R$), we construct `fractionalGmaPairing`, identify its
   `totalReducibilityIdeal` with `fractionalProductIdeal R B C`, establish the trace- and
   determinant-compatible $R$-algebra isomorphism `fractionalMatrixOrderAlgEquiv` with the
   fractional matrix $R$-order $\bigl(\begin{smallmatrix} R & B \\ C & R \end{smallmatrix}\bigr)
   \subseteq M_2(K)$, prove invariance of `totalReducibilityIdeal` under $(B, C) \mapsto
   (\varpi^m B, \varpi^{-m} C)$, characterize stabilizers of `scaledFirstCoordLattice`, and deduce
   primitive-rescaling normalization `exists_primitive_rescale_fractionalGma`.
3. **Unconditional Multi-Ring Producers and Sharpness**:
   We instantiate all constructions unconditionally over $\mathbb{Z}_2$, $\mathbb{Z}_3$, and
   $\mathbb{Q}[\varepsilon]$, and establish sharpness of both fractional non-integrality under
   scaling and intermediate cross-product quotienting on the $3$-block Heisenberg GMA.

## References

* J. Bellaïche and G. Chenevier (2009), *Families of Galois representations and Selmer groups*,
  Astérisque 324, Chapter 1 (§1.3, §1.5, Proposition 1.5.1, Theorem 1.5.5, Proposition 1.5.6).
* K. A. Ribet (1976), *A modular construction of unramified $p$-extensions of
  $\mathbb{Q}(\mu_p)$*, Invent. Math. 34, 151–162.
* K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476.
-/

@[expose] public section

open scoped Pointwise DualNumber
open ModularityLifting.RibetLattice.DvrLattice
open ModularityLifting.RibetLattice.BlockExtension
open ModularityLifting.RibetLattice.GmaAlgebra
open ModularityLifting.RibetLattice.ReducibilityIdeal

namespace ModularityLifting.RibetLattice.FractionalGmaBridge

/-! ### 1. Cohomological Bridge from GMA Reducibility Ideals to `groupCohomology.H1` -/

section GmaCohomologyBridge

/-- Equivalence between Bellaïche–Chenevier's `IsTwistedCocycle` and membership in
`BlockExtension.CharExtCocycle` over any commutative ring $k$. -/
theorem isTwistedCocycle_iff_mem_charExtCocycle {k G : Type*} [CommRing k] [Group G]
    (χ₁ χ₂ : G →* kˣ) (c : G → k) :
    IsTwistedCocycle k G χ₁ χ₂ c ↔ c ∈ CharExtCocycle k G χ₁ χ₂ := by
  refine ⟨fun hc => mem_charExtCocycle_iff.mpr fun g h => ?_, fun hc g h => ?_⟩
  · have hgh : c (g * h) = (χ₁ g : k) * c h + (χ₂ h : k) * c g := hc g h
    rw [hgh, mul_comm (χ₂ h : k) (c g)]
  · have hgh : c (g * h) = (χ₁ g : k) * c h + c g * (χ₂ h : k) :=
      mem_charExtCocycle_iff.mp hc g h
    rw [hgh, mul_comm (c g) (χ₂ h : k)]

/-- Canonical $k$-linear isomorphism identifying `twistedCocycleSubmodule` with
`CharExtCocycle`. -/
def twistedToCharExtCocycle (k G : Type*) [CommRing k] [Group G] (χ₁ χ₂ : G →* kˣ) :
    twistedCocycleSubmodule k G χ₁ χ₂ ≃ₗ[k] CharExtCocycle k G χ₁ χ₂ where
  toFun c := ⟨c.1, (isTwistedCocycle_iff_mem_charExtCocycle χ₁ χ₂ c.1).mp c.2⟩
  invFun c := ⟨c.1, (isTwistedCocycle_iff_mem_charExtCocycle χ₁ χ₂ c.1).mpr c.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem twistedToCharExtCocycle_apply {k G : Type*} [CommRing k] [Group G]
    (χ₁ χ₂ : G →* kˣ) (c : twistedCocycleSubmodule k G χ₁ χ₂) (g : G) :
    (twistedToCharExtCocycle k G χ₁ χ₂ c).1 g = c.1 g := rfl

@[simp]
theorem twistedToCharExtCocycle_symm_apply {k G : Type*} [CommRing k] [Group G]
    (χ₁ χ₂ : G →* kˣ) (c : CharExtCocycle k G χ₁ χ₂) (g : G) :
    ((twistedToCharExtCocycle k G χ₁ χ₂).symm c).1 g = c.1 g := rfl

/-- Compatibility of `twistedToCharExtCocycle` with principal $1$-coboundaries:
$(\chi_1(g) - \chi_2(g)) \mu = (-\mu)(\chi_2(g) - \chi_1(g))$. -/
theorem twistedToCharExtCocycle_coboundary {k G : Type*} [CommRing k] [Group G]
    (χ₁ χ₂ : G →* kˣ) (μ : k) :
    twistedToCharExtCocycle k G χ₁ χ₂ (coboundaryLinearMap k G χ₁ χ₂ μ) =
      charExtCoboundaryMap k G χ₁ χ₂ (-μ) := by
  refine Subtype.ext (funext fun g => ?_)
  have hlhs : (coboundaryLinearMap k G χ₁ χ₂ μ).1 g = ((χ₁ g : k) - (χ₂ g : k)) * μ := rfl
  rw [twistedToCharExtCocycle_apply, hlhs, charExtCoboundaryMap_apply]
  ring

/-- Canonical $k$-linear isomorphism identifying Bellaïche–Chenevier's `CharExtOne` with
`BlockExtension.CharExtOneSpace`. -/
def charExtOneEquivCharExtOneSpace (k G : Type*) [CommRing k] [Group G] (χ₁ χ₂ : G →* kˣ) :
    CharExtOne k G χ₁ χ₂ ≃ₗ[k] CharExtOneSpace k G χ₁ χ₂ := by
  refine Submodule.Quotient.equiv (twistedCoboundarySubmodule k G χ₁ χ₂)
    (CharExtCoboundary k G χ₁ χ₂) (twistedToCharExtCocycle k G χ₁ χ₂) ?_
  ext c
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨c₀, hc₀, rfl⟩
    have hzero : (Submodule.Quotient.mk c₀ : CharExtOne k G χ₁ χ₂) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hc₀
    rcases (mk_charExtOne_eq_zero_iff c₀).mp hzero with ⟨μ, hμ⟩
    rw [mem_charExtCoboundary_iff]
    refine ⟨-μ, Subtype.ext (funext fun g => ?_)⟩
    change (-μ) * ((χ₂ g : k) - (χ₁ g : k)) = c₀.1 g
    rw [hμ g]
    ring
  · intro hc
    rcases mem_charExtCoboundary_iff.mp hc with ⟨a, rfl⟩
    refine ⟨coboundaryLinearMap k G χ₁ χ₂ (-a), ?_, ?_⟩
    · have hmk : (Submodule.Quotient.mk (coboundaryLinearMap k G χ₁ χ₂ (-a)) :
          CharExtOne k G χ₁ χ₂) = 0 :=
        (mk_charExtOne_eq_zero_iff _).mpr ⟨-a, fun _ => rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).mp hmk
    · change twistedToCharExtCocycle k G χ₁ χ₂ (coboundaryLinearMap k G χ₁ χ₂ (-a)) =
        charExtCoboundaryMap k G χ₁ χ₂ a
      rw [twistedToCharExtCocycle_coboundary, neg_neg]

@[simp]
theorem charExtOneEquivCharExtOneSpace_mk {k G : Type*} [CommRing k] [Group G]
    (χ₁ χ₂ : G →* kˣ) (c : twistedCocycleSubmodule k G χ₁ χ₂) :
    charExtOneEquivCharExtOneSpace k G χ₁ χ₂ (Submodule.Quotient.mk c) =
      charExtOneClass (twistedToCharExtCocycle k G χ₁ χ₂ c) := rfl

section UniverseAlignedCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G]

/-- Canonical $k$-linear isomorphism from `ReducibilityIdeal.CharExtOne` onto Mathlib's
`groupCohomology.H1 (charTwistRep χ₁ χ₂)`. -/
noncomputable def charExtOneEquivGroupH1 (χ₁ χ₂ : G →* kˣ) :
    CharExtOne k G χ₁ χ₂ ≃ₗ[k] groupCohomology.H1 (charTwistRep χ₁ χ₂) :=
  (charExtOneEquivCharExtOneSpace k G χ₁ χ₂).trans (charExtOneEquivH1 χ₁ χ₂)

@[simp]
theorem charExtOneEquivGroupH1_apply (χ₁ χ₂ : G →* kˣ) (x : CharExtOne k G χ₁ χ₂) :
    charExtOneEquivGroupH1 χ₁ χ₂ x =
      charExtOneEquivH1 χ₁ χ₂ (charExtOneEquivCharExtOneSpace k G χ₁ χ₂ x) := rfl

end UniverseAlignedCohomology

section LocalGmaToH1

universe u
variable {R B C G : Type u} [CommRing R] [IsLocalRing R]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Group G]

/-- Representation-theoretic `CharExtCocycle` induced by an $R$-linear functional
`f : B →ₗ[R] IsLocalRing.ResidueField R` on the upper-right GMA block of `ρ`. -/
noncomputable def gmaDualCharCocycle (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) (f : B →ₗ[R] IsLocalRing.ResidueField R) :
    CharExtCocycle (IsLocalRing.ResidueField R) G
      (residualCharFirst P hP ρ) (residualCharSecond P hP ρ) :=
  twistedToCharExtCocycle (IsLocalRing.ResidueField R) G
    (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)
    ⟨cocycleOfDual ρ f, isTwistedCocycle_cocycleOfDual P hP ρ f⟩

@[simp]
theorem gmaDualCharCocycle_apply (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) (f : B →ₗ[R] IsLocalRing.ResidueField R) (g : G) :
    (gmaDualCharCocycle P hP ρ f).1 g = f (ρ g).1.b := rfl

/-- Induced $k$-linear map from off-diagonal dual morphisms `B →ₗ[R] k` into
`BlockExtension.CharExtOneSpace`. -/
noncomputable def gmaDualToCharExtOneSpace (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) :
    (B →ₗ[R] IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
      CharExtOneSpace (IsLocalRing.ResidueField R) G
        (residualCharFirst P hP ρ) (residualCharSecond P hP ρ) :=
  (charExtOneEquivCharExtOneSpace (IsLocalRing.ResidueField R) G
    (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)).toLinearMap.comp
    (extClassMap P hP ρ)

@[simp]
theorem gmaDualToCharExtOneSpace_apply (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) (f : B →ₗ[R] IsLocalRing.ResidueField R) :
    gmaDualToCharExtOneSpace P hP ρ f = charExtOneClass (gmaDualCharCocycle P hP ρ f) := rfl

/-- Induced $k$-linear map from off-diagonal dual morphisms `B →ₗ[R] k` directly into Mathlib's
`groupCohomology.H1 (charTwistRep χ₁ χ₂)`. -/
noncomputable def gmaDualToGroupH1 (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) :
    (B →ₗ[R] IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
      groupCohomology.H1
        (charTwistRep (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)) :=
  (charExtOneEquivH1 (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)).toLinearMap.comp
    (gmaDualToCharExtOneSpace P hP ρ)

@[simp]
theorem gmaDualToGroupH1_apply (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) (f : B →ₗ[R] IsLocalRing.ResidueField R) :
    gmaDualToGroupH1 P hP ρ f =
      charExtOneEquivH1 (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)
        (gmaDualToCharExtOneSpace P hP ρ f) := rfl

/-- **Bellaïche–Chenevier Injectivity into `CharExtOneSpace`**: under normalization at $g_0$ with
$\chi_1(g_0) \ne \chi_2(g_0)$ and $R$-generation of $B$ by $b(\rho(G))$,
`gmaDualToCharExtOneSpace` is injective. -/
theorem gmaDualToCharExtOneSpace_injective (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) {g₀ : G}
    (hχ : residualCharFirst P hP ρ g₀ ≠ residualCharSecond P hP ρ g₀)
    (hb₀ : (ρ g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ g).1.b)) = ⊤) :
    Function.Injective (gmaDualToCharExtOneSpace P hP ρ) :=
  (charExtOneEquivCharExtOneSpace (IsLocalRing.ResidueField R) G
    (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)).injective.comp
    (extClassMap_injective P hP ρ hχ hb₀ hspan)

/-- **Bellaïche–Chenevier Theorem 1.5.5 in `groupCohomology.H1` Form**: under normalization at
$g_0$ with $\chi_1(g_0) \ne \chi_2(g_0)$ and $R$-generation of $B$ by $b(\rho(G))$, the $k$-linear
map `gmaDualToGroupH1 : (B →ₗ[R] k) →ₗ[k] groupCohomology.H1 (charTwistRep χ₁ χ₂)` is
injective. -/
theorem gmaDualToGroupH1_injective (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) {g₀ : G}
    (hχ : residualCharFirst P hP ρ g₀ ≠ residualCharSecond P hP ρ g₀)
    (hb₀ : (ρ g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ g).1.b)) = ⊤) :
    Function.Injective (gmaDualToGroupH1 P hP ρ) :=
  (charExtOneEquivH1 (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)).injective.comp
    (gmaDualToCharExtOneSpace_injective P hP ρ hχ hb₀ hspan)

/-- **Urban–Bellaïche Non-Zero `H¹` and Non-Semisimple Matrix Realization**: when $B$ is finitely
generated and nontrivial over $(R, \mathfrak{m})$, there exists `f : B →ₗ[R] k` yielding a nonzero
class in `groupCohomology.H1 (charTwistRep χ₁ χ₂)`, an obstructed complementary-eigenvector upper-
triangular representation, and a nontrivial unipotent commutator in $\mathrm{GL}_2(k)$. -/
theorem exists_gmaDualToGroupH1_ne_zero_of_fg_nontrivial [Module.Finite R B] [Nontrivial B]
    (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) {g₀ : G}
    (hχ : residualCharFirst P hP ρ g₀ ≠ residualCharSecond P hP ρ g₀)
    (hb₀ : (ρ g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ g).1.b)) = ⊤) :
    ∃ f : B →ₗ[R] IsLocalRing.ResidueField R,
      gmaDualToGroupH1 P hP ρ f ≠ 0 ∧
      (¬ ∃ (v : Fin 2 → IsLocalRing.ResidueField R) (μ : G → IsLocalRing.ResidueField R),
        v 1 ≠ 0 ∧ ∀ g : G, (charUpperTriMat (gmaDualCharCocycle P hP ρ f) g).mulVec v =
          μ g • v) ∧
      ∃ h₁ h₂ : G,
        charUpperTriRep (gmaDualCharCocycle P hP ρ f) (h₁ * h₂ * h₁⁻¹ * h₂⁻¹) ≠ 1 := by
  obtain ⟨f, hf_ext⟩ := exists_nonSplit_extClass_of_fg_nontrivial P hP ρ hχ hb₀ hspan
  have hclass_ne : charExtOneClass (gmaDualCharCocycle P hP ρ f) ≠ 0 := by
    rw [← gmaDualToCharExtOneSpace_apply]
    exact fun h0 => hf_ext ((charExtOneEquivCharExtOneSpace (IsLocalRing.ResidueField R) G
      (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)).map_eq_zero_iff.mp h0)
  have hh1_ne : gmaDualToGroupH1 P hP ρ f ≠ 0 := by
    rw [gmaDualToGroupH1_apply, gmaDualToCharExtOneSpace_apply]
    exact fun h0 => hclass_ne ((charExtOneEquivH1 _ _).map_eq_zero_iff.mp h0)
  have hχ_ne : residualCharFirst P hP ρ ≠ residualCharSecond P hP ρ := fun heq =>
    hχ (DFunLike.congr_fun heq g₀)
  obtain ⟨h₁, h₂, hcomm_ne, _⟩ :=
    exists_nontrivial_commutator_unipotent hχ_ne (gmaDualCharCocycle P hP ρ f) hclass_ne
  exact ⟨f, hh1_ne,
    (charExtOneClass_ne_zero_iff_no_compl_eigenvector (gmaDualCharCocycle P hP ρ f)).mp hclass_ne,
    h₁, h₂, hcomm_ne⟩

/-- Dimension bound: under the Theorem 1.5.5 hypotheses, `finrank_k Hom_R(B, k)` is bounded by
`finrank_k CharExtOneSpace` and equivalently `finrank_k H¹(G, k(χ₁ χ₂⁻¹))`. -/
theorem finrank_gmaDual_le_finrank_charExtOneSpace (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) {g₀ : G}
    (hχ : residualCharFirst P hP ρ g₀ ≠ residualCharSecond P hP ρ g₀)
    (hb₀ : (ρ g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ g).1.b)) = ⊤)
    [Module.Finite (IsLocalRing.ResidueField R)
      (CharExtOneSpace (IsLocalRing.ResidueField R) G
        (residualCharFirst P hP ρ) (residualCharSecond P hP ρ))] :
    Module.finrank (IsLocalRing.ResidueField R) (B →ₗ[R] IsLocalRing.ResidueField R) ≤
      Module.finrank (IsLocalRing.ResidueField R)
        (CharExtOneSpace (IsLocalRing.ResidueField R) G
          (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)) ∧
      Module.finrank (IsLocalRing.ResidueField R)
        (CharExtOneSpace (IsLocalRing.ResidueField R) G
          (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)) =
        Module.finrank (IsLocalRing.ResidueField R)
          (groupCohomology.H1
            (charTwistRep (residualCharFirst P hP ρ) (residualCharSecond P hP ρ))) :=
  ⟨LinearMap.finrank_le_finrank_of_injective
      (gmaDualToCharExtOneSpace_injective P hP ρ hχ hb₀ hspan),
    (charExtOneEquivH1 (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)).finrank_eq⟩

/-- **Multiplicity-One Cyclic Off-Diagonal Corollary** (Bellaïche–Chenevier, *Astérisque* 324,
Theorem 1.5.5(ii)): when `Module.finrank k (CharExtOneSpace k G χ₁ χ₂) ≤ 1` and $B$ is finitely
generated over $(R, \mathfrak{m})$, the dual space `B →ₗ[R] k` has $k$-dimension at most $1$ and
$B$ itself is a cyclic $R$-module (`∃ b₀ : B, Submodule.span R {b₀} = ⊤`). -/
theorem gma_multiplicity_one_cyclic_offDiag [Module.Finite R B]
    (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) {g₀ : G}
    (hχ : residualCharFirst P hP ρ g₀ ≠ residualCharSecond P hP ρ g₀)
    (hb₀ : (ρ g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ g).1.b)) = ⊤)
    [Module.Finite (IsLocalRing.ResidueField R)
      (CharExtOneSpace (IsLocalRing.ResidueField R) G
        (residualCharFirst P hP ρ) (residualCharSecond P hP ρ))]
    (hmult : Module.finrank (IsLocalRing.ResidueField R)
      (CharExtOneSpace (IsLocalRing.ResidueField R) G
        (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)) ≤ 1) :
    Module.finrank (IsLocalRing.ResidueField R) (B →ₗ[R] IsLocalRing.ResidueField R) ≤ 1 ∧
      ∃ b₀ : B, Submodule.span R {b₀} = ⊤ := by
  have hinj := gmaDualToCharExtOneSpace_injective P hP ρ hχ hb₀ hspan
  refine ⟨(LinearMap.finrank_le_finrank_of_injective hinj).trans hmult, ?_⟩
  by_contra hnot_cyc
  have hB_nt : Nontrivial B := by
    by_contra hsub
    have hs : Subsingleton B := not_nontrivial_iff_subsingleton.mp hsub
    refine hnot_cyc ⟨0, eq_top_iff.mpr fun x _ => ?_⟩
    rw [Subsingleton.elim x (0 : B)]
    exact Submodule.zero_mem _
  obtain ⟨f₁, hf₁_ne⟩ := exists_linearMap_residueField_ne_zero (R := R) (B := B)
  have hex_b₁ : ∃ b₁ : B, f₁ b₁ ≠ 0 := by
    by_contra hall
    exact hf₁_ne (LinearMap.ext fun x => of_not_not fun hx => hall ⟨x, hx⟩)
  obtain ⟨b₁, hb₁⟩ := hex_b₁
  let N₁ : Submodule R B := Submodule.span R {b₁}
  have hQ_nt : Nontrivial (B ⧸ N₁) :=
    Submodule.Quotient.nontrivial_iff.mpr fun htop => hnot_cyc ⟨b₁, htop⟩
  obtain ⟨g₂, hg₂_ne⟩ := exists_linearMap_residueField_ne_zero (R := R) (B := B ⧸ N₁)
  let f₂ : B →ₗ[R] IsLocalRing.ResidueField R := g₂.comp N₁.mkQ
  have hf₂_b₁ : f₂ b₁ = 0 := by
    change g₂ (Submodule.Quotient.mk b₁) = 0
    rw [(Submodule.Quotient.mk_eq_zero N₁).mpr (Submodule.subset_span (Set.mem_singleton b₁)),
      map_zero]
  have hex_b₂ : ∃ b₂ : B, f₂ b₂ ≠ 0 := by
    by_contra hall
    refine hg₂_ne (LinearMap.ext fun q => ?_)
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N₁ q
    exact of_not_not fun hb => hall ⟨b, hb⟩
  obtain ⟨b₂, hb₂⟩ := hex_b₂
  let ι : (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R) →ₗ[IsLocalRing.ResidueField R]
      (B →ₗ[R] IsLocalRing.ResidueField R) :=
    { toFun := fun p => p.1 • f₁ + p.2 • f₂
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_add, smul_eq_mul,
          mul_smul] }
  have hι_inj : Function.Injective ι := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro p hp
    have hp₁ : p.1 * f₁ b₁ + p.2 * f₂ b₁ = 0 := by
      simpa [ι] using LinearMap.congr_fun (LinearMap.mem_ker.mp hp) b₁
    rw [hf₂_b₁, mul_zero, add_zero] at hp₁
    have hc₁ : p.1 = 0 := (mul_eq_zero.mp hp₁).resolve_right hb₁
    have hp₂ : p.1 * f₁ b₂ + p.2 * f₂ b₂ = 0 := by
      simpa [ι] using LinearMap.congr_fun (LinearMap.mem_ker.mp hp) b₂
    rw [hc₁, zero_mul, zero_add] at hp₂
    exact Prod.ext hc₁ ((mul_eq_zero.mp hp₂).resolve_right hb₂)
  let θ := (gmaDualToCharExtOneSpace P hP ρ).comp ι
  have hθ_inj : Function.Injective θ := hinj.comp hι_inj
  have hle := LinearMap.finrank_le_finrank_of_injective hθ_inj
  have hprod : Module.finrank (IsLocalRing.ResidueField R)
      (IsLocalRing.ResidueField R × IsLocalRing.ResidueField R) = 2 := by
    rw [Module.finrank_prod, Module.finrank_self]
  omega

/-- **Cohomological Vanishing and Reducibility-Ideal Obstruction**: if
`groupCohomology.H1 (charTwistRep χ₁ χ₂)` is a `Subsingleton`, then under the Theorem 1.5.5
hypotheses `B →ₗ[R] k` is a `Subsingleton`, and if $B$ is finitely generated over $R$ then
`Subsingleton B` and `totalReducibilityIdeal P = ⊥`. -/
theorem gma_subsingleton_h1_obstruction [Module.Finite R B]
    (P : GmaPairing R B C)
    (hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal R)
    (ρ : G →* (GmaTwoBlock P)ˣ) {g₀ : G}
    (hχ : residualCharFirst P hP ρ g₀ ≠ residualCharSecond P hP ρ g₀)
    (hb₀ : (ρ g₀).1.b = 0)
    (hspan : Submodule.span R (Set.range (fun g : G => (ρ g).1.b)) = ⊤)
    (hsub : Subsingleton
      (groupCohomology.H1
        (charTwistRep (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)))) :
    Subsingleton (B →ₗ[R] IsLocalRing.ResidueField R) ∧
      Subsingleton B ∧
      totalReducibilityIdeal P = ⊥ := by
  have hinj := gmaDualToGroupH1_injective P hP ρ hχ hb₀ hspan
  have hB_sub : Subsingleton B := by
    by_contra hnot
    have _ : Nontrivial B := not_subsingleton_iff_nontrivial.mp hnot
    obtain ⟨f, hf_ne, _⟩ := exists_gmaDualToGroupH1_ne_zero_of_fg_nontrivial P hP ρ hχ hb₀ hspan
    exact hf_ne (Subsingleton.elim _ 0)
  refine ⟨hinj.subsingleton, hB_sub, ?_⟩
  rw [eq_bot_iff, totalReducibilityIdeal_le_iff]
  intro b c
  rw [Subsingleton.elim b 0, map_zero, LinearMap.zero_apply]
  exact Ideal.zero_mem ⊥

end LocalGmaToH1

end GmaCohomologyBridge

/-! ### 2. Fractional-Submodule GMA Orders in $M_2(K)$ and DVR Lattice-Scaling Invariance -/

section FractionalGmaOrders

/-- Integrality condition $B \cdot C \subseteq R$ for a pair of fractional $R$-submodules
$B, C \subseteq K$. -/
def IsIntegralFractionalPair (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    (B C : Submodule R K) : Prop :=
  ∀ b ∈ B, ∀ c ∈ C, ∃ r : R, algebraMap R K r = b * c

@[simp]
theorem isIntegralFractionalPair_iff (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    {B C : Submodule R K} :
    IsIntegralFractionalPair R B C ↔ ∀ b ∈ B, ∀ c ∈ C, ∃ r : R, algebraMap R K r = b * c :=
  Iff.rfl

/-- The canonical integral $R$-submodule $R \subseteq K$ inside the fraction field $K$. -/
def integralSubmodule (R K : Type*) [CommRing R] [Field K] [Algebra R K] : Submodule R K where
  carrier := Set.range (algebraMap R K)
  add_mem' := by
    rintro _ _ ⟨r₁, rfl⟩ ⟨r₂, rfl⟩
    exact ⟨r₁ + r₂, map_add (algebraMap R K) r₁ r₂⟩
  zero_mem' := ⟨0, map_zero (algebraMap R K)⟩
  smul_mem' := by
    rintro r₁ _ ⟨r₂, rfl⟩
    exact ⟨r₁ * r₂, by rw [Algebra.smul_def, map_mul]⟩

@[simp]
theorem mem_integralSubmodule_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K] {x : K} :
    x ∈ integralSubmodule R K ↔ ∃ r : R, algebraMap R K r = x := Iff.rfl

/-- Principal fractional $R$-submodule $R \cdot x \subseteq K$ generated by $x \in K$. -/
def principalFracSubmodule (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    (x : K) : Submodule R K :=
  Submodule.span R {x}

@[simp]
theorem mem_principalFracSubmodule_iff {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {x y : K} :
    y ∈ principalFracSubmodule R x ↔ ∃ r : R, algebraMap R K r * x = y := by
  rw [principalFracSubmodule, Submodule.mem_span_singleton]
  refine ⟨fun ⟨r, hr⟩ => ⟨r, ?_⟩, fun ⟨r, hr⟩ => ⟨r, ?_⟩⟩
  · rwa [Algebra.smul_def] at hr
  · rwa [Algebra.smul_def]

theorem isIntegralFractionalPair_integralSubmodule (R K : Type*) [CommRing R] [Field K]
    [Algebra R K] :
    IsIntegralFractionalPair R (integralSubmodule R K) (integralSubmodule R K) := by
  rintro _ ⟨r₁, rfl⟩ _ ⟨r₂, rfl⟩
  exact ⟨r₁ * r₂, map_mul (algebraMap R K) r₁ r₂⟩

theorem isIntegralFractionalPair_principal {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {x y : K} {c₀ : R} (hxy : x * y = algebraMap R K c₀) :
    IsIntegralFractionalPair R (principalFracSubmodule R x) (principalFracSubmodule R y) := by
  rintro b hb c hc
  rcases mem_principalFracSubmodule_iff.mp hb with ⟨r₁, rfl⟩
  rcases mem_principalFracSubmodule_iff.mp hc with ⟨r₂, rfl⟩
  refine ⟨r₁ * r₂ * c₀, ?_⟩
  calc
    algebraMap R K (r₁ * r₂ * c₀)
      = algebraMap R K r₁ * algebraMap R K r₂ * (x * y) := by rw [map_mul, map_mul, hxy]
    _ = algebraMap R K r₁ * x * (algebraMap R K r₂ * y) := by ring

/-- Ideal of $R$ generated by all integral products $r \in R$ representing $b \cdot c \in K$ for
$b \in B, c \in C$. -/
def fractionalProductIdeal (R : Type*) {K : Type*} [CommRing R] [Field K] [Algebra R K]
    (B C : Submodule R K) : Ideal R :=
  Ideal.span { r : R | ∃ b ∈ B, ∃ c ∈ C, algebraMap R K r = b * c }

/-- Scaling $(B, C) \mapsto (u \cdot B, u^{-1} \cdot C)$ by any unit $u \in K^\times$ preserves
`IsIntegralFractionalPair`. -/
theorem IsIntegralFractionalPair.units_smul {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {B C : Submodule R K} (hBC : IsIntegralFractionalPair R B C) (u : Kˣ) :
    IsIntegralFractionalPair R (u • B) (u⁻¹ • C) := by
  intro b' hb' c' hc'
  rcases (Submodule.mem_smul_pointwise_iff_exists b' u B).mp hb' with ⟨b, hb, rfl⟩
  rcases (Submodule.mem_smul_pointwise_iff_exists c' u⁻¹ C).mp hc' with ⟨c, hc, rfl⟩
  rcases hBC b hb c hc with ⟨r, hr⟩
  refine ⟨r, ?_⟩
  rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul]
  have hu : (u : K) * (↑u⁻¹ : K) = 1 := Units.mul_inv u
  linear_combination hr - b * c * hu

/-- Invariance of `fractionalProductIdeal` under opposite scaling $(u \cdot B, u^{-1} \cdot C)$. -/
theorem fractionalProductIdeal_units_smul {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (B C : Submodule R K) (u : Kˣ) :
    fractionalProductIdeal R (u • B) (u⁻¹ • C) = fractionalProductIdeal R B C := by
  have hle : ∀ (B' C' : Submodule R K) (v : Kˣ),
      fractionalProductIdeal R (v • B') (v⁻¹ • C') ≤ fractionalProductIdeal R B' C' := by
    intro B' C' v
    rw [fractionalProductIdeal, Ideal.span_le]
    rintro r ⟨b', hb', c', hc', hr⟩
    rcases (Submodule.mem_smul_pointwise_iff_exists b' v B').mp hb' with ⟨b, hb, rfl⟩
    rcases (Submodule.mem_smul_pointwise_iff_exists c' v⁻¹ C').mp hc' with ⟨c, hc, rfl⟩
    refine Ideal.subset_span ⟨b, hb, c, hc, ?_⟩
    rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul] at hr
    have hv : (v : K) * (↑v⁻¹ : K) = 1 := Units.mul_inv v
    linear_combination hr + b * c * hv
  refine le_antisymm (hle B C u) ?_
  have h1 := hle (u • B) (u⁻¹ • C) u⁻¹
  rwa [inv_inv, inv_smul_smul, smul_inv_smul] at h1

/-- `integralSubmodule R K` is a full $R$-lattice in $K$. -/
theorem isFullDvrLattice_integralSubmodule (R K : Type*) [CommRing R] [Field K] [Algebra R K] :
    IsFullDvrLattice K (integralSubmodule R K) := by
  rw [isFullDvrLattice_iff]
  refine ⟨⟨{1}, le_antisymm ?_ ?_⟩, eq_top_iff.mpr fun x _ => ?_⟩
  · rw [Submodule.span_le]
    rintro _ ha
    rw [Finset.mem_singleton.mp ha]
    exact ⟨1, map_one (algebraMap R K)⟩
  · rintro _ ⟨r, rfl⟩
    have hr : algebraMap R K r = r • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [hr]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Finset.mem_coe.mpr (by simp)))
  · rw [(mul_one x).symm]
    exact Submodule.smul_mem _ x (Submodule.subset_span ⟨1, map_one (algebraMap R K)⟩)

section FractionRingPairing

variable {R K : Type*} [CommRing R] [Field K] [Algebra R K] [IsFractionRing R K]

/-- Concrete fractional-submodule `GmaPairing` $(b, c) \mapsto b c \in R$ attached to fractional
$R$-submodules $B, C \subseteq K$ satisfying `IsIntegralFractionalPair R B C`. -/
noncomputable def fractionalGmaPairing {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) : GmaPairing R ↥B ↥C where
  mulBC :=
    { toFun := fun b =>
        { toFun := fun c => (hBC b.1 b.2 c.1 c.2).choose
          map_add' := fun c₁ c₂ => IsFractionRing.injective R K (by
            rw [map_add, (hBC b.1 b.2 (c₁ + c₂).1 (c₁ + c₂).2).choose_spec,
              (hBC b.1 b.2 c₁.1 c₁.2).choose_spec, (hBC b.1 b.2 c₂.1 c₂.2).choose_spec]
            exact mul_add b.1 c₁.1 c₂.1)
          map_smul' := fun r c => IsFractionRing.injective R K (by
            rw [RingHom.id_apply, smul_eq_mul, map_mul,
              (hBC b.1 b.2 (r • c).1 (r • c).2).choose_spec,
              (hBC b.1 b.2 c.1 c.2).choose_spec, SetLike.val_smul, Algebra.smul_def]
            ring) }
      map_add' := fun b₁ b₂ => LinearMap.ext fun c => IsFractionRing.injective R K (by
        change algebraMap R K (hBC (b₁ + b₂).1 (b₁ + b₂).2 c.1 c.2).choose =
          algebraMap R K ((hBC b₁.1 b₁.2 c.1 c.2).choose + (hBC b₂.1 b₂.2 c.1 c.2).choose)
        rw [map_add, (hBC (b₁ + b₂).1 (b₁ + b₂).2 c.1 c.2).choose_spec,
          (hBC b₁.1 b₁.2 c.1 c.2).choose_spec, (hBC b₂.1 b₂.2 c.1 c.2).choose_spec]
        exact add_mul b₁.1 b₂.1 c.1)
      map_smul' := fun r b => LinearMap.ext fun c => IsFractionRing.injective R K (by
        change algebraMap R K (hBC (r • b).1 (r • b).2 c.1 c.2).choose =
          algebraMap R K (r * (hBC b.1 b.2 c.1 c.2).choose)
        rw [map_mul, (hBC (r • b).1 (r • b).2 c.1 c.2).choose_spec,
          (hBC b.1 b.2 c.1 c.2).choose_spec, SetLike.val_smul, Algebra.smul_def]
        ring) }
  assoc_B b₁ b₂ c := Subtype.ext (by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Algebra.smul_def,
      (hBC b₁.1 b₁.2 c.1 c.2).choose_spec, (hBC b₂.1 b₂.2 c.1 c.2).choose_spec]
    ring)
  assoc_C b c₁ c₂ := Subtype.ext (by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, SetLike.val_smul, Algebra.smul_def,
      (hBC b.1 b.2 c₁.1 c₁.2).choose_spec, (hBC b.1 b.2 c₂.1 c₂.2).choose_spec]
    ring)

@[simp]
theorem algebraMap_fractionalGmaPairing_mulBC {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (b : ↥B) (c : ↥C) :
    algebraMap R K ((fractionalGmaPairing hBC).mulBC b c) = b.1 * c.1 := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  exact (hBC b.1 b.2 c.1 c.2).choose_spec

/-- Exact identification of `totalReducibilityIdeal (fractionalGmaPairing hBC)` with
`fractionalProductIdeal R B C`. -/
theorem totalReducibilityIdeal_fractionalGmaPairing {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) :
    totalReducibilityIdeal (fractionalGmaPairing hBC) = fractionalProductIdeal R B C := by
  apply le_antisymm
  · rw [totalReducibilityIdeal_le_iff]
    intro b c
    exact Ideal.subset_span
      ⟨b.1, b.2, c.1, c.2, algebraMap_fractionalGmaPairing_mulBC hBC b c⟩
  · rw [fractionalProductIdeal, Ideal.span_le]
    rintro r ⟨b, hb, c, hc, hr⟩
    have heq : (fractionalGmaPairing hBC).mulBC ⟨b, hb⟩ ⟨c, hc⟩ = r :=
      IsFractionRing.injective R K
        ((algebraMap_fractionalGmaPairing_mulBC hBC ⟨b, hb⟩ ⟨c, hc⟩).trans hr.symm)
    rw [← heq]
    exact mulBC_mem_totalReducibilityIdeal (fractionalGmaPairing hBC) ⟨b, hb⟩ ⟨c, hc⟩

/-- Containment criterion $B \cdot C \subseteq I$ for a proper ideal $I \subsetneq R$ implies
$1 \notin I_{\mathrm{tot}}$. -/
theorem one_notMem_totalReducibilityIdeal_of_fractional_le {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) {I : Ideal R} (hproper : I ≠ ⊤)
    (hle : ∀ b ∈ B, ∀ c ∈ C, ∀ r : R, algebraMap R K r = b * c → r ∈ I) :
    totalReducibilityIdeal (fractionalGmaPairing hBC) ≤ I ∧
      (1 : R) ∉ totalReducibilityIdeal (fractionalGmaPairing hBC) := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  have htot : totalReducibilityIdeal (fractionalGmaPairing hBC) ≤ I := by
    rw [totalReducibilityIdeal_le_iff]
    exact fun b c => hle b.1 b.2 c.1 c.2 _ (algebraMap_fractionalGmaPairing_mulBC hBC b c)
  exact ⟨htot, fun h1 => hproper ((Ideal.eq_top_iff_one I).mpr (htot h1))⟩

/-- Canonical $R$-algebra embedding `GmaTwoBlock (fractionalGmaPairing hBC) →ₐ[R] M_2(K)` sending
$(a, b, c, d)$ to $\bigl(\begin{smallmatrix} a & b \\ c & d \end{smallmatrix}\bigr)$. -/
noncomputable def fractionalGmaToMatrix {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) :
    GmaTwoBlock (fractionalGmaPairing hBC) →ₐ[R] Matrix (Fin 2) (Fin 2) K where
  toFun x := Matrix.of ![![algebraMap R K x.a, x.b.1], ![x.c.1, algebraMap R K x.d]]
  map_one' := by simp [Matrix.one_fin_two]
  map_mul' x y := by
    rw [Matrix.mul_fin_two]
    ext i j
    fin_cases i
    · fin_cases j
      · simp [algebraMap_fractionalGmaPairing_mulBC]
      · simp only [GmaTwoBlock.mul_b, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Submodule.coe_add, SetLike.val_smul, Algebra.smul_def]
        ring
    · fin_cases j
      · simp only [GmaTwoBlock.mul_c, Fin.mk_one, Fin.zero_eta, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
          Matrix.cons_val_one, Submodule.coe_add, SetLike.val_smul, Algebra.smul_def]
        ring
      · simp only [GmaTwoBlock.mul_d, Fin.mk_one, Matrix.of_apply, Matrix.cons_val',
          Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, map_add, map_mul,
          algebraMap_fractionalGmaPairing_mulBC]
        ring
  map_zero' := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  map_add' x y := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp
      · simp
    · fin_cases j
      · simp
      · simp
  commutes' r := by
    ext i j
    fin_cases i
    · fin_cases j
      · simp [Algebra.algebraMap_eq_smul_one]
      · simp [Algebra.algebraMap_eq_smul_one]
    · fin_cases j
      · simp [Algebra.algebraMap_eq_smul_one]
      · simp [Algebra.algebraMap_eq_smul_one]

@[simp]
theorem fractionalGmaToMatrix_apply {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (x : GmaTwoBlock (fractionalGmaPairing hBC)) :
    fractionalGmaToMatrix hBC x =
      Matrix.of ![![algebraMap R K x.a, x.b.1], ![x.c.1, algebraMap R K x.d]] := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  rfl

/-- Injectivity of `fractionalGmaToMatrix`. -/
theorem fractionalGmaToMatrix_injective {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) :
    Function.Injective (fractionalGmaToMatrix hBC) := fun _ _ hxy =>
  GmaTwoBlock.ext
    (IsFractionRing.injective R K (congrArg (fun M : Matrix _ _ _ => M 0 0) hxy))
    (Subtype.ext (congrArg (fun M : Matrix _ _ _ => M 0 1) hxy))
    (Subtype.ext (congrArg (fun M : Matrix _ _ _ => M 1 0) hxy))
    (IsFractionRing.injective R K (congrArg (fun M : Matrix _ _ _ => M 1 1) hxy))

/-- Trace compatibility between `fractionalGmaToMatrix` and `gmaTrace`. -/
theorem trace_fractionalGmaToMatrix {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (x : GmaTwoBlock (fractionalGmaPairing hBC)) :
    Matrix.trace (fractionalGmaToMatrix hBC x) =
      algebraMap R K (gmaTrace (fractionalGmaPairing hBC) x) := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  simp [Matrix.trace, Fin.sum_univ_two, map_add]

/-- Determinant compatibility between `fractionalGmaToMatrix` and `gmaDet`. -/
theorem det_fractionalGmaToMatrix {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (x : GmaTwoBlock (fractionalGmaPairing hBC)) :
    Matrix.det (fractionalGmaToMatrix hBC x) =
      algebraMap R K (gmaDet (fractionalGmaPairing hBC) x) := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  simp [Matrix.det_fin_two, map_sub, map_mul, algebraMap_fractionalGmaPairing_mulBC]

/-- The fractional GMA matrix $R$-order $\bigl(\begin{smallmatrix} R & B \\ C & R
\end{smallmatrix}\bigr) \subseteq M_2(K)$ as an $R$-subalgebra of `Matrix (Fin 2) (Fin 2) K`. -/
noncomputable def fractionalMatrixSubalgebra {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) : Subalgebra R (Matrix (Fin 2) (Fin 2) K) :=
  (fractionalGmaToMatrix hBC).range

/-- Explicit entrywise characterization of matrices belonging to `fractionalMatrixSubalgebra`. -/
theorem mem_fractionalMatrixSubalgebra_iff {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) {M : Matrix (Fin 2) (Fin 2) K} :
    M ∈ fractionalMatrixSubalgebra hBC ↔
      M 0 0 ∈ integralSubmodule R K ∧ M 0 1 ∈ B ∧ M 1 0 ∈ C ∧ M 1 1 ∈ integralSubmodule R K := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  refine ⟨fun ⟨x, hx⟩ => hx ▸ ⟨⟨x.a, rfl⟩, x.b.2, x.c.2, ⟨x.d, rfl⟩⟩, ?_⟩
  rintro ⟨⟨a, ha⟩, hb, hc, ⟨d, hd⟩⟩
  refine ⟨⟨a, ⟨M 0 1, hb⟩, ⟨M 1 0, hc⟩, d⟩, ?_⟩
  ext i j
  fin_cases i
  · fin_cases j
    · exact ha
    · rfl
  · fin_cases j
    · rfl
    · exact hd

/-- Canonical $R$-algebra isomorphism from the fractional matrix order
$\bigl(\begin{smallmatrix} R & B \\ C & R \end{smallmatrix}\bigr) \subseteq M_2(K)$ onto
`GmaTwoBlock (fractionalGmaPairing hBC)`. -/
noncomputable def fractionalMatrixOrderAlgEquiv {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) :
    fractionalMatrixSubalgebra hBC ≃ₐ[R] GmaTwoBlock (fractionalGmaPairing hBC) :=
  (AlgEquiv.ofInjective (fractionalGmaToMatrix hBC) (fractionalGmaToMatrix_injective hBC)).symm

theorem fractionalGmaToMatrix_fractionalMatrixOrderAlgEquiv {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (M : fractionalMatrixSubalgebra hBC) :
    fractionalGmaToMatrix hBC (fractionalMatrixOrderAlgEquiv hBC M) = M.1 :=
  congrArg Subtype.val
    ((AlgEquiv.ofInjective (fractionalGmaToMatrix hBC)
      (fractionalGmaToMatrix_injective hBC)).apply_symm_apply M)

variable [IsDomain R]

/-- Scaling $(B, C) \mapsto (\varpi^m B, \varpi^{-m} C)$ by any integer power of an irreducible
uniformizer $\varpi$ preserves `IsIntegralFractionalPair`. -/
theorem IsIntegralFractionalPair.zpow_uniformizer {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) :
    IsIntegralFractionalPair R (((algebraMap R K ϖ) ^ m) • B)
      (((algebraMap R K ϖ) ^ (-m)) • C) := by
  rw [← uniformizerUnit_zpow_smul_eq hϖ m B, ← uniformizerUnit_zpow_smul_eq hϖ (-m) C, zpow_neg]
  exact hBC.units_smul (uniformizerUnit K hϖ ^ m)

/-- **Reducibility-Ideal Scaling Invariance**: rescaling $(B, C) \mapsto (\varpi^m B,
\varpi^{-m} C)$ leaves `totalReducibilityIdeal` strictly invariant. -/
theorem totalReducibilityIdeal_zpow_uniformizer_eq {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) {ϖ : R} (hϖ : Irreducible ϖ) (m : ℤ) :
    totalReducibilityIdeal (fractionalGmaPairing (hBC.zpow_uniformizer hϖ m)) =
      totalReducibilityIdeal (fractionalGmaPairing hBC) := by
  rw [totalReducibilityIdeal_fractionalGmaPairing, totalReducibilityIdeal_fractionalGmaPairing,
    ← uniformizerUnit_zpow_smul_eq hϖ m B, ← uniformizerUnit_zpow_smul_eq hϖ (-m) C, zpow_neg,
    fractionalProductIdeal_units_smul]

omit [IsDomain R] in
/-- Explicit $R$-algebra isomorphism of two-block GMAs induced by scaling
$(B, C) \mapsto (u \cdot B, u^{-1} \cdot C)$. -/
noncomputable def rescaleFractionalGmaAlgEquiv {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (u : Kˣ) :
    GmaTwoBlock (fractionalGmaPairing hBC) ≃ₐ[R]
      GmaTwoBlock (fractionalGmaPairing (hBC.units_smul u)) where
  toFun x :=
    { a := x.a
      b := ⟨u • x.b.1, Submodule.smul_mem_pointwise_smul x.b.1 u B x.b.2⟩
      c := ⟨u⁻¹ • x.c.1, Submodule.smul_mem_pointwise_smul x.c.1 u⁻¹ C x.c.2⟩
      d := x.d }
  invFun y :=
    { a := y.a
      b := ⟨u⁻¹ • y.b.1, by
        rcases (Submodule.mem_smul_pointwise_iff_exists y.b.1 u B).mp y.b.2 with ⟨b, hb, hEq⟩
        rw [← hEq, inv_smul_smul]
        exact hb⟩
      c := ⟨u • y.c.1, by
        rcases (Submodule.mem_smul_pointwise_iff_exists y.c.1 u⁻¹ C).mp y.c.2 with ⟨c, hc, hEq⟩
        rw [← hEq, smul_inv_smul]
        exact hc⟩
      d := y.d }
  left_inv x := GmaTwoBlock.ext rfl (Subtype.ext (inv_smul_smul u x.b.1))
    (Subtype.ext (smul_inv_smul u x.c.1)) rfl
  right_inv y := GmaTwoBlock.ext rfl (Subtype.ext (smul_inv_smul u y.b.1))
    (Subtype.ext (inv_smul_smul u y.c.1)) rfl
  map_mul' x y := by
    have hpair : ∀ (b : ↥B) (c : ↥C),
        (fractionalGmaPairing (hBC.units_smul u)).mulBC
          ⟨u • b.1, Submodule.smul_mem_pointwise_smul b.1 u B b.2⟩
          ⟨u⁻¹ • c.1, Submodule.smul_mem_pointwise_smul c.1 u⁻¹ C c.2⟩ =
        (fractionalGmaPairing hBC).mulBC b c := fun b c => by
      let b' : ↥(u • B) := ⟨u • b.1, Submodule.smul_mem_pointwise_smul b.1 u B b.2⟩
      let c' : ↥(u⁻¹ • C) := ⟨u⁻¹ • c.1, Submodule.smul_mem_pointwise_smul c.1 u⁻¹ C c.2⟩
      apply IsFractionRing.injective R K
      change algebraMap R K ((fractionalGmaPairing (hBC.units_smul u)).mulBC b' c') =
        algebraMap R K ((fractionalGmaPairing hBC).mulBC b c)
      rw [algebraMap_fractionalGmaPairing_mulBC, algebraMap_fractionalGmaPairing_mulBC]
      change (u • b.1) * (u⁻¹ • c.1) = b.1 * c.1
      rw [Units.smul_def, Units.smul_def, smul_eq_mul, smul_eq_mul]
      have hu : (u : K) * (↑u⁻¹ : K) = 1 := Units.mul_inv u
      linear_combination b.1 * c.1 * hu
    refine GmaTwoBlock.ext (by simp only [GmaTwoBlock.mul_a, hpair]) ?_ ?_
      (by simp only [GmaTwoBlock.mul_d, hpair])
    · exact Subtype.ext (by
        simp only [GmaTwoBlock.mul_b, Submodule.coe_add, SetLike.val_smul, smul_add, smul_comm u])
    · exact Subtype.ext (by
        simp only [GmaTwoBlock.mul_c, Submodule.coe_add, SetLike.val_smul, smul_add,
          smul_comm u⁻¹])
  map_add' x y := GmaTwoBlock.ext rfl (Subtype.ext (smul_add u x.b.1 y.b.1))
    (Subtype.ext (smul_add u⁻¹ x.c.1 y.c.1)) rfl
  commutes' _ := GmaTwoBlock.ext rfl (Subtype.ext (smul_zero u)) (Subtype.ext (smul_zero u⁻¹)) rfl

omit [IsDomain R] in
theorem gmaTrace_rescaleFractionalGmaAlgEquiv {B C : Submodule R K}
    (hBC : IsIntegralFractionalPair R B C) (u : Kˣ)
    (x : GmaTwoBlock (fractionalGmaPairing hBC)) :
    gmaTrace (fractionalGmaPairing (hBC.units_smul u)) (rescaleFractionalGmaAlgEquiv hBC u x) =
      gmaTrace (fractionalGmaPairing hBC) x := by
  have hinj := IsFractionRing.injective R K
  let _ := hinj
  rfl

/-- Exact bridge between `DvrLattice.scaledFirstCoordLattice` ($\varpi R e_0 \oplus R e_1$) and
rescaled fractional GMA orders: a matrix $M \in M_2(K)$ stabilizes `scaledFirstCoordLattice R K ϖ`
if and only if $M$ belongs to the rescaled fractional GMA order
$\bigl(\begin{smallmatrix} R & \varpi R \\ \varpi^{-1} R & R \end{smallmatrix}\bigr)$. -/
theorem matrix_stabilizes_scaledFirstCoordLattice_iff {ϖ : R} (hϖ : Irreducible ϖ)
    (M : Matrix (Fin 2) (Fin 2) K) :
    (∀ v ∈ scaledFirstCoordLattice R K ϖ, M.mulVec v ∈ scaledFirstCoordLattice R K ϖ) ↔
      M ∈ fractionalMatrixSubalgebra
        ((isIntegralFractionalPair_integralSubmodule R K).units_smul (uniformizerUnit K hϖ)) := by
  let u := uniformizerUnit K hϖ
  have hϖK_ne : algebraMap R K ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  rw [mem_fractionalMatrixSubalgebra_iff]
  constructor
  · intro hstab
    have he₀_mem : ![algebraMap R K ϖ, (0 : K)] ∈ scaledFirstCoordLattice R K ϖ :=
      mem_scaledFirstCoordLattice_iff.mpr ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    have he₁_mem : ![(0 : K), 1] ∈ scaledFirstCoordLattice R K ϖ :=
      mem_scaledFirstCoordLattice_iff.mpr ⟨⟨0, by simp⟩, ⟨1, by simp⟩⟩
    rcases mem_scaledFirstCoordLattice_iff.mp (hstab _ he₀_mem) with ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    rcases mem_scaledFirstCoordLattice_iff.mp (hstab _ he₁_mem) with ⟨⟨b, hb⟩, ⟨d, hd⟩⟩
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, mul_one, zero_add, map_mul] at ha hc hb hd
    refine ⟨⟨a, mul_left_cancel₀ hϖK_ne (ha.trans (mul_comm _ _))⟩, ?_, ?_, ⟨d, hd⟩⟩
    · refine (Submodule.mem_smul_pointwise_iff_exists _ u (integralSubmodule R K)).mpr
        ⟨algebraMap R K b, ⟨b, rfl⟩, ?_⟩
      simpa [u, Units.smul_def] using hb
    · refine (Submodule.mem_smul_pointwise_iff_exists _ u⁻¹ (integralSubmodule R K)).mpr
        ⟨algebraMap R K c, ⟨c, rfl⟩, ?_⟩
      rw [Units.smul_def, Units.val_inv_eq_inv_val, coe_uniformizerUnit, smul_eq_mul,
        inv_mul_eq_iff_eq_mul₀ hϖK_ne]
      exact hc.trans (mul_comm _ _)
  · rintro ⟨⟨a, ha⟩, hb, hc, ⟨d, hd⟩⟩ v hv
    rcases mem_scaledFirstCoordLattice_iff.mp hv with ⟨⟨r₀, hr₀⟩, ⟨r₁, hr₁⟩⟩
    rcases (Submodule.mem_smul_pointwise_iff_exists _ u (integralSubmodule R K)).mp hb with
      ⟨_, ⟨b, rfl⟩, hb_eq⟩
    rcases (Submodule.mem_smul_pointwise_iff_exists _ u⁻¹ (integralSubmodule R K)).mp hc with
      ⟨_, ⟨c, rfl⟩, hc_eq⟩
    rw [Units.smul_def, coe_uniformizerUnit, smul_eq_mul] at hb_eq
    rw [Units.smul_def, Units.val_inv_eq_inv_val, coe_uniformizerUnit, smul_eq_mul] at hc_eq
    have hc_mul : algebraMap R K ϖ * M 1 0 = algebraMap R K c := by
      rw [← hc_eq, ← mul_assoc, mul_inv_cancel₀ hϖK_ne, one_mul]
    rw [mem_scaledFirstCoordLattice_iff]
    refine ⟨⟨a * r₀ + b * r₁, ?_⟩, ⟨c * r₀ + d * r₁, ?_⟩⟩
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ← ha, ← hb_eq, ← hr₀,
        ← hr₁, map_mul, map_add]
      ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, ← hd, ← hr₀, ← hr₁,
        map_mul, map_add]
      calc
        algebraMap R K c * algebraMap R K r₀ + algebraMap R K d * algebraMap R K r₁
          = (algebraMap R K ϖ * M 1 0) * algebraMap R K r₀ +
              algebraMap R K d * algebraMap R K r₁ := by rw [hc_mul]
        _ = M 1 0 * (algebraMap R K ϖ * algebraMap R K r₀) +
              algebraMap R K d * algebraMap R K r₁ := by ring

/-- **DVR Primitive-Rescaling Normalization of Fractional GMA Orders**: over a DVR $R$ with
uniformizer $\varpi$, for any full fractional lattice $B \subseteq K$ and $C \subseteq K$ with
`IsIntegralFractionalPair R B C`, `DvrLattice.exists_primitive_rescale` produces $m \in \mathbb{Z}$
normalizing $\varpi^m B = R$ (`integralSubmodule R K`) while rescaling $C \mapsto \varpi^{-m} C$
without changing `totalReducibilityIdeal`. -/
theorem exists_primitive_rescale_fractionalGma [IsDiscreteValuationRing R]
    {ϖ : R} (hϖ : Irreducible ϖ) {B C : Submodule R K}
    (hB : IsFullDvrLattice K B) (hBC : IsIntegralFractionalPair R B C) :
    ∃ m : ℤ,
      (((algebraMap R K ϖ) ^ m) • B) = integralSubmodule R K ∧
      totalReducibilityIdeal (fractionalGmaPairing (hBC.zpow_uniformizer hϖ m)) =
        totalReducibilityIdeal (fractionalGmaPairing hBC) := by
  obtain ⟨m, hle, -, hnot_le, -⟩ :=
    DvrLattice.exists_primitive_rescale hϖ hB (isFullDvrLattice_integralSubmodule R K)
  refine ⟨m, le_antisymm hle ?_, totalReducibilityIdeal_zpow_uniformizer_eq hBC hϖ m⟩
  by_contra hnot_ge
  refine hnot_le (fun x hx => ?_)
  rcases hle hx with ⟨r, rfl⟩
  by_cases hr_unit : IsUnit r
  · obtain ⟨u_r, rfl⟩ := hr_unit
    have h1_mem : (1 : K) ∈ ((algebraMap R K ϖ) ^ m) • B := by
      have hm := (((algebraMap R K ϖ) ^ m) • B).smul_mem (↑u_r⁻¹ : R) hx
      rwa [Algebra.smul_def, ← map_mul, Units.inv_mul, map_one] at hm
    refine False.elim (hnot_ge fun y hy => ?_)
    rcases hy with ⟨s, rfl⟩
    have hs : algebraMap R K s = s • (1 : K) := by rw [Algebra.smul_def, mul_one]
    rw [hs]
    exact (((algebraMap R K ϖ) ^ m) • B).smul_mem s h1_mem
  · have hr_mem : r ∈ Ideal.span {ϖ} := by
      rw [← hϖ.maximalIdeal_eq]
      by_contra hnot_mem
      exact hr_unit (IsLocalRing.notMem_maximalIdeal.mp hnot_mem)
    rcases Ideal.mem_span_singleton.mp hr_mem with ⟨q, rfl⟩
    refine (Submodule.mem_smul_pointwise_iff_exists _ ϖ (integralSubmodule R K)).mpr
      ⟨algebraMap R K q, ⟨q, rfl⟩, ?_⟩
    rw [Algebra.smul_def, map_mul]

end FractionRingPairing

end FractionalGmaOrders

/-! ### 3. Unconditional Multi-Ring Producers and Sharpness -/

section ConcreteProducersAndSharpness

local instance instFactPrimeTwoBridge : Fact (Nat.Prime 2) := ⟨by decide⟩

local instance instFactPrimeThreeBridge : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- **Producer 1 (`p = 2`) for Fractional GMA Orders and Non-Integral Scaling Sharpness**:
Over $\mathbb{Z}_2 \subset \mathbb{Q}_2$, $(\mathbb{Z}_2, 2\mathbb{Z}_2)$ has
`totalReducibilityIdeal` equal to $(2)$, embeds nontrivially into $M_2(\mathbb{Q}_2)$, and rescales
by $2^{-1} \in \mathbb{Q}_2^\times$ to $(2^{-1}\mathbb{Z}_2, 4\mathbb{Z}_2)$ where $B' \not\le
\mathbb{Z}_2$ (demonstrating that `IsIntegralFractionalPair` strictly generalizes integral ideals
$B, C \subseteq R$) while keeping `totalReducibilityIdeal` equal to $(2)$. -/
theorem padicTwo_fractionalGma_and_sharpness_witness :
    let B₂ := principalFracSubmodule ℤ_[2] (1 : ℚ_[2])
    let h12 : (1 : ℚ_[2]) * 2 = algebraMap ℤ_[2] ℚ_[2] 2 :=
      (one_mul (2 : ℚ_[2])).trans (map_ofNat (algebraMap ℤ_[2] ℚ_[2]) 2).symm
    let hBC₂ := isIntegralFractionalPair_principal h12
    let P₂ := fractionalGmaPairing hBC₂
    let u₂ := uniformizerUnit ℚ_[2] (PadicInt.irreducible_p (p := 2))
    totalReducibilityIdeal P₂ = Ideal.span {(2 : ℤ_[2])} ∧
      ⊥ < totalReducibilityIdeal P₂ ∧
      totalReducibilityIdeal P₂ < ⊤ ∧
      ¬ (u₂⁻¹ • B₂ ≤ integralSubmodule ℤ_[2] ℚ_[2]) ∧
      totalReducibilityIdeal (fractionalGmaPairing (hBC₂.units_smul u₂⁻¹)) =
        Ideal.span {(2 : ℤ_[2])} ∧
      ∃ M : fractionalMatrixSubalgebra hBC₂,
        gmaTrace (fractionalGmaPairing (hBC₂.units_smul u₂))
          (rescaleFractionalGmaAlgEquiv hBC₂ u₂ (fractionalMatrixOrderAlgEquiv hBC₂ M)) = 2 ∧
        Matrix.det M.1 = -1 := by
  intro B₂ h12 hBC₂ P₂ u₂
  have h2_irr : Irreducible (2 : ℤ_[2]) := PadicInt.irreducible_p (p := 2)
  have htot2 : totalReducibilityIdeal P₂ = Ideal.span {(2 : ℤ_[2])} := by
    rw [totalReducibilityIdeal_fractionalGmaPairing]
    apply le_antisymm
    · rw [fractionalProductIdeal, Ideal.span_le]
      rintro r ⟨b, hb, c, hc, hr⟩
      rcases mem_principalFracSubmodule_iff.mp hb with ⟨r₁, rfl⟩
      rcases mem_principalFracSubmodule_iff.mp hc with ⟨r₂, rfl⟩
      have hmul : algebraMap ℤ_[2] ℚ_[2] r = algebraMap ℤ_[2] ℚ_[2] (2 * (r₁ * r₂)) := by
        rw [hr, map_mul, map_mul, map_ofNat]
        ring
      rw [IsFractionRing.injective ℤ_[2] ℚ_[2] hmul]
      exact Ideal.mem_span_singleton.mpr ⟨r₁ * r₂, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨1, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩,
        2, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩, h12.symm⟩
  have hbot_lt : ⊥ < totalReducibilityIdeal P₂ := by
    rw [htot2, bot_lt_iff_ne_bot]
    intro hbot
    have hm : (2 : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2])} := Ideal.mem_span_singleton_self 2
    rw [hbot, Ideal.mem_bot] at hm
    exact h2_irr.ne_zero hm
  have hlt_top : totalReducibilityIdeal P₂ < ⊤ := by
    rw [htot2, lt_top_iff_ne_top]
    intro htop
    have hm : (1 : ℤ_[2]) ∈ Ideal.span {(2 : ℤ_[2])} := by
      rw [htop]
      trivial
    rcases Ideal.mem_span_singleton.mp hm with ⟨q, hq⟩
    exact h2_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q, hq.symm⟩)
  have hnot_int : ¬ (u₂⁻¹ • B₂ ≤ integralSubmodule ℤ_[2] ℚ_[2]) := fun hle => by
    have hmem : u₂⁻¹ • (1 : ℚ_[2]) ∈ u₂⁻¹ • B₂ :=
      Submodule.smul_mem_pointwise_smul 1 u₂⁻¹ B₂ (mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩)
    rcases hle hmem with ⟨r, hr⟩
    have hmul : algebraMap ℤ_[2] ℚ_[2] (2 * r) = algebraMap ℤ_[2] ℚ_[2] 1 := by
      rw [map_mul, map_one, hr, Units.smul_def, smul_eq_mul, mul_one,
        ← coe_uniformizerUnit ℚ_[2] h2_irr]
      exact Units.mul_inv u₂
    have h1 := IsFractionRing.injective ℤ_[2] ℚ_[2] hmul
    exact h2_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨r, h1⟩)
  have htot_res : totalReducibilityIdeal (fractionalGmaPairing (hBC₂.units_smul u₂⁻¹)) =
      Ideal.span {(2 : ℤ_[2])} := by
    rw [totalReducibilityIdeal_fractionalGmaPairing, fractionalProductIdeal_units_smul,
      ← totalReducibilityIdeal_fractionalGmaPairing hBC₂, htot2]
  have hM_mem : (Matrix.of ![![(1 : ℚ_[2]), 1], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℚ_[2]) ∈
      fractionalMatrixSubalgebra hBC₂ := by
    rw [mem_fractionalMatrixSubalgebra_iff]
    exact ⟨⟨1, map_one _⟩, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩,
      mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩, ⟨1, map_one _⟩⟩
  let M : fractionalMatrixSubalgebra hBC₂ := ⟨Matrix.of ![![(1 : ℚ_[2]), 1], ![2, 1]], hM_mem⟩
  refine ⟨htot2, hbot_lt, hlt_top, hnot_int, htot_res, M, ?_, ?_⟩
  · rw [gmaTrace_rescaleFractionalGmaAlgEquiv]
    apply IsFractionRing.injective ℤ_[2] ℚ_[2]
    rw [← trace_fractionalGmaToMatrix, fractionalGmaToMatrix_fractionalMatrixOrderAlgEquiv,
      map_ofNat]
    change Matrix.trace (Matrix.of ![![(1 : ℚ_[2]), 1], ![2, 1]]) = 2
    simp only [Matrix.trace, Fin.sum_univ_two, Fin.isValue, Matrix.diag_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    norm_num
  · change Matrix.det (Matrix.of ![![(1 : ℚ_[2]), 1], ![2, 1]]) = -1
    rw [Matrix.det_fin_two_of]
    norm_num

/-- **Producer 2 (`p = 3`) for Fractional GMA Orders and `gmaDualToGroupH1`**:
Over $\mathbb{Z}_3 \subset \mathbb{Q}_3$, the fractional Iwahori pair $(\mathbb{Z}_3,
3\mathbb{Z}_3)$ has `totalReducibilityIdeal = (3) = \mathfrak{m}_{\mathbb{Z}_3}$, normalizes via
`exists_primitive_rescale_fractionalGma`, and its unit group induces an injective map
`gmaDualToGroupH1` with a nonzero cohomology class in `groupCohomology.H1`. -/
theorem padicThree_fractionalGma_and_groupH1_witness :
    let B₃ := principalFracSubmodule ℤ_[3] (1 : ℚ_[3])
    let h13 : (1 : ℚ_[3]) * 3 = algebraMap ℤ_[3] ℚ_[3] 3 :=
      (one_mul (3 : ℚ_[3])).trans (map_ofNat (algebraMap ℤ_[3] ℚ_[3]) 3).symm
    let hBC₃ := isIntegralFractionalPair_principal h13
    let P₃ := fractionalGmaPairing hBC₃
    let u₃ := uniformizerUnit ℚ_[3] (PadicInt.irreducible_p (p := 3))
    totalReducibilityIdeal P₃ = Ideal.span {(3 : ℤ_[3])} ∧
      (∃ hP₃ : totalReducibilityIdeal P₃ ≤ IsLocalRing.maximalIdeal ℤ_[3],
        Function.Injective (gmaDualToGroupH1 P₃ hP₃ (MonoidHom.id (GmaTwoBlock P₃)ˣ)) ∧
        ∃ f : ↥B₃ →ₗ[ℤ_[3]] IsLocalRing.ResidueField ℤ_[3],
          gmaDualToGroupH1 P₃ hP₃ (MonoidHom.id (GmaTwoBlock P₃)ˣ) f ≠ 0 ∧
          gmaDualToCharExtOneSpace P₃ hP₃ (MonoidHom.id (GmaTwoBlock P₃)ˣ) f ≠ 0) ∧
      ∃ M : fractionalMatrixSubalgebra hBC₃,
        gmaTrace (fractionalGmaPairing (hBC₃.units_smul u₃))
          (rescaleFractionalGmaAlgEquiv hBC₃ u₃ (fractionalMatrixOrderAlgEquiv hBC₃ M)) = 2 ∧
        Matrix.det (fractionalGmaToMatrix hBC₃ (fractionalMatrixOrderAlgEquiv hBC₃ M)) = -2 := by
  intro B₃ h13 hBC₃ P₃ u₃
  have h3_irr : Irreducible (3 : ℤ_[3]) := PadicInt.irreducible_p (p := 3)
  have htot3 : totalReducibilityIdeal P₃ = Ideal.span {(3 : ℤ_[3])} := by
    rw [totalReducibilityIdeal_fractionalGmaPairing]
    apply le_antisymm
    · rw [fractionalProductIdeal, Ideal.span_le]
      rintro r ⟨b, hb, c, hc, hr⟩
      rcases mem_principalFracSubmodule_iff.mp hb with ⟨r₁, rfl⟩
      rcases mem_principalFracSubmodule_iff.mp hc with ⟨r₂, rfl⟩
      have hmul : algebraMap ℤ_[3] ℚ_[3] r = algebraMap ℤ_[3] ℚ_[3] (3 * (r₁ * r₂)) := by
        rw [hr, map_mul, map_mul, map_ofNat]
        ring
      rw [IsFractionRing.injective ℤ_[3] ℚ_[3] hmul]
      exact Ideal.mem_span_singleton.mpr ⟨r₁ * r₂, rfl⟩
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨1, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩,
        3, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩, h13.symm⟩
  have hP₃ : totalReducibilityIdeal P₃ ≤ IsLocalRing.maximalIdeal ℤ_[3] := by
    rw [htot3, h3_irr.maximalIdeal_eq]
  let ρ₃ := MonoidHom.id (GmaTwoBlock P₃)ˣ
  let g₀ : (GmaTwoBlock P₃)ˣ :=
    { val := ⟨1, 0, 0, -1⟩
      inv := ⟨1, 0, 0, -1⟩
      val_inv := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp)
      inv_val := GmaTwoBlock.ext (by simp) (by simp) (by simp) (by simp) }
  have hχ : residualCharFirst P₃ hP₃ ρ₃ g₀ ≠ residualCharSecond P₃ hP₃ ρ₃ g₀ := fun heq => by
    have hval : IsLocalRing.residue ℤ_[3] 1 = IsLocalRing.residue ℤ_[3] (-1) :=
      congrArg Units.val heq
    have h2_zero : IsLocalRing.residue ℤ_[3] 2 = 0 := by
      have h2 : (2 : ℤ_[3]) = 1 + 1 := by norm_num
      rw [h2, map_add]
      have hneg : IsLocalRing.residue ℤ_[3] (-1) = -IsLocalRing.residue ℤ_[3] 1 := map_neg _ 1
      rw [hneg] at hval
      linear_combination hval
    have hm := (IsLocalRing.residue_eq_zero_iff _).mp h2_zero
    rw [h3_irr.maximalIdeal_eq, Ideal.mem_span_singleton] at hm
    rcases hm with ⟨u, hu⟩
    have h1 : (3 : ℤ_[3]) * (2 * u - 1) = 1 := by linear_combination -2 * hu
    exact h3_irr.not_isUnit ⟨⟨3, 2 * u - 1, h1, mul_comm (3 : ℤ_[3]) _ ▸ h1⟩, rfl⟩
  have hb₀ : (ρ₃ g₀).1.b = 0 := rfl
  let b₁_elem : ↥B₃ := ⟨1, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩⟩
  have hspan : Submodule.span ℤ_[3] (Set.range (fun g : (GmaTwoBlock P₃)ˣ => (ρ₃ g).1.b)) = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨y, hy⟩ _
    rcases mem_principalFracSubmodule_iff.mp hy with ⟨r, rfl⟩
    have heq : (⟨algebraMap ℤ_[3] ℚ_[3] r * 1, hy⟩ : ↥B₃) = r • b₁_elem :=
      Subtype.ext (by simp [b₁_elem, Algebra.smul_def])
    rw [heq]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨GmaTwoBlock.upperUnit P₃ b₁_elem, rfl⟩)
  have hB₃_eq : B₃ = integralSubmodule ℤ_[3] ℚ_[3] := by
    ext y
    simp [B₃]
  have hB₃_full : IsFullDvrLattice ℚ_[3] B₃ :=
    hB₃_eq ▸ isFullDvrLattice_integralSubmodule ℤ_[3] ℚ_[3]
  have _ : Module.Finite ℤ_[3] ↥B₃ := hB₃_full.finite
  have _ : Nontrivial ↥B₃ := Submodule.nontrivial_iff_ne_bot.mpr hB₃_full.ne_bot
  obtain ⟨f, hf_h1, _⟩ :=
    exists_gmaDualToGroupH1_ne_zero_of_fg_nontrivial P₃ hP₃ ρ₃ hχ hb₀ hspan
  have hf_ext : gmaDualToCharExtOneSpace P₃ hP₃ ρ₃ f ≠ 0 := fun h0 => by
    rw [gmaDualToGroupH1_apply, h0, map_zero] at hf_h1
    exact hf_h1 rfl
  have hM_mem : (Matrix.of ![![(1 : ℚ_[3]), 1], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℚ_[3]) ∈
      fractionalMatrixSubalgebra hBC₃ := by
    rw [mem_fractionalMatrixSubalgebra_iff]
    exact ⟨⟨1, map_one _⟩, mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩,
      mem_principalFracSubmodule_iff.mpr ⟨1, by simp⟩, ⟨1, map_one _⟩⟩
  let M : fractionalMatrixSubalgebra hBC₃ := ⟨Matrix.of ![![(1 : ℚ_[3]), 1], ![3, 1]], hM_mem⟩
  refine ⟨htot3, ⟨hP₃, gmaDualToGroupH1_injective P₃ hP₃ ρ₃ hχ hb₀ hspan, f, hf_h1, hf_ext⟩,
    M, ?_, ?_⟩
  · rw [gmaTrace_rescaleFractionalGmaAlgEquiv]
    apply IsFractionRing.injective ℤ_[3] ℚ_[3]
    rw [← trace_fractionalGmaToMatrix, fractionalGmaToMatrix_fractionalMatrixOrderAlgEquiv,
      map_ofNat]
    change Matrix.trace (Matrix.of ![![(1 : ℚ_[3]), 1], ![3, 1]]) = 2
    simp only [Matrix.trace, Fin.sum_univ_two, Fin.isValue, Matrix.diag_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_one]
    norm_num
  · rw [fractionalGmaToMatrix_fractionalMatrixOrderAlgEquiv]
    change Matrix.det (Matrix.of ![![(1 : ℚ_[3]), 1], ![3, 1]]) = -2
    rw [Matrix.det_fin_two_of]
    norm_num

/-- **Producer 3 (`DualNumber ℚ`) for `gmaDualToGroupH1` and `charExtOneEquivGroupH1`**:
Over the equicharacteristic-$0$ local ring $\mathbb{Q}[\varepsilon]$, `dualNumberGmaPairing`
induces an injective map `gmaDualToGroupH1` and produces a nonzero class in `groupCohomology.H1`. -/
theorem dualNumber_gmaDualToGroupH1_witness :
    let P := dualNumberGmaPairing
    let hP : totalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal (DualNumber ℚ) :=
      totalReducibilityIdeal_dualNumber_eq_maximalIdeal.le
    let ρ := MonoidHom.id (GmaTwoBlock P)ˣ
    Function.Injective (gmaDualToGroupH1 P hP ρ) ∧
      ∃ f : DualNumber ℚ →ₗ[DualNumber ℚ] IsLocalRing.ResidueField (DualNumber ℚ),
        gmaDualToGroupH1 P hP ρ f ≠ 0 ∧
        gmaDualToCharExtOneSpace P hP ρ f ≠ 0 ∧
        charExtOneEquivGroupH1 (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)
          (extClassMap P hP ρ f) ≠ 0 := by
  intro P hP ρ
  obtain ⟨g₀, hχ, hb₀, hspanB, _, f, hf_ne⟩ := dualNumberGma_witness_nonSplit_extClass
  have hinj := gmaDualToGroupH1_injective P hP ρ hχ hb₀ hspanB
  have h1_ne : gmaDualToCharExtOneSpace P hP ρ f ≠ 0 := fun h0 =>
    hf_ne ((charExtOneEquivCharExtOneSpace _ _ _ _).map_eq_zero_iff.mp h0)
  have hh1_ne : gmaDualToGroupH1 P hP ρ f ≠ 0 := fun h0 =>
    h1_ne ((charExtOneEquivH1 _ _).map_eq_zero_iff.mp h0)
  have heq_h1 : charExtOneEquivGroupH1 (residualCharFirst P hP ρ) (residualCharSecond P hP ρ)
      (extClassMap P hP ρ f) = gmaDualToGroupH1 P hP ρ f := rfl
  exact ⟨hinj, f, hh1_ne, h1_ne, heq_h1 ▸ hh1_ne⟩

/-- **Heisenberg `CharExtCocycle` Sharpness**: over any field $K$, the unquotiented $(0, 2)$ entry
functional on the $3$-block upper-triangular Heisenberg GMA fails membership in `CharExtCocycle`. -/
theorem not_mem_charExtCocycle_heisenberg_entry02 (K : Type*) [Field K] :
    let P := upperTriMultiGmaPairing K 3
    let hP : multiTotalReducibilityIdeal P ≤ IsLocalRing.maximalIdeal K :=
      (multiTotalReducibilityIdeal_upperTri K 3).trans_le bot_le
    let ρ := MonoidHom.id (MultiBlockGma P)ˣ
    (fun g : (MultiBlockGma P)ˣ =>
      IsLocalRing.residue K (g.1.entry (0 : Fin 3) (2 : Fin 3) ⟨Fin.zero_le 2⟩)) ∉
      CharExtCocycle (IsLocalRing.ResidueField K) (MultiBlockGma P)ˣ
        (multiResidualChar P hP ρ (0 : Fin 3))
        (multiResidualChar P hP ρ (2 : Fin 3)) := by
  intro P hP ρ hmem
  exact not_isTwistedCocycle_heisenberg_entry02 K
    ((isTwistedCocycle_iff_mem_charExtCocycle _ _ _).mpr hmem)

end ConcreteProducersAndSharpness

end ModularityLifting.RibetLattice.FractionalGmaBridge
