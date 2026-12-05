module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.LieTwoArithmetic
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RackModule

import PaperLib.Meta.Megatheorem
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AltCollapseProof
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.BraidedSpace.DiagonalBridge
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.HeckenbergerTable
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.LieTwoCollapse
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.PslTwoNichols
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
import PaperLib.RepresentationTheory.NicholsAlgebraClassification.TetrahedralNichols
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Nichols Algebras over $\mathrm{SL}_2(q)$, $\mathrm{PSL}_2(q)$, and Alternating Groups

Canonical megatheorem pillars, (under standard Lean axioms) unipotent-collapse and
centralizer-cohomology foundations,
standard `@[megatheorem_corollary]` consequences, and (under standard Lean axioms) base-case and
hypothesis-sharpness
witnesses for Nichols algebras over $\mathrm{SL}_2(q)$, $\mathrm{PSL}_2(q)$, $\mathfrak{A}_4$, and
alternating groups $\mathfrak{A}_n$.

## Main declarations

- **Group-level $p$-unipotent Nichols collapse**: `HasUnipotentNicholsCollapse`, arbitrary-fiber
  upgrade `not_finite_inducedYD_of_hasUnipotentNicholsCollapse`, and isomorphism invariance
  `HasUnipotentNicholsCollapse.of_mulEquiv`.
- **Canonical megatheorems**:
  - `lieTwo_unipotent_nichols_collapse` (Freyre–Graña–Vendramin 2007 Prop. 3.1/3.6, Lem. 3.7;
    2010 Lem. 2.2): $p$-unipotent collapse for $\mathrm{SL}_2(\mathbb{F}_{p^m})$ and
    $\mathrm{PSL}_2(\mathbb{F}_{p^m})$ whenever $p^m \notin \{2, 3\}$.
  - `tetrahedral_neg_one_nichols_finite` (Heckenberger–Lochmann–Vendramin 2012, Prop. 36):
    $72$-dimensional Nichols algebra on the tetrahedral $3$-unipotent class
    $\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}$ at constant cocycle $q = -1$.
  - `psl2_simple_yd_nichols_classification` (Freyre–Graña–Vendramin 2007 Thm. 1.1; 2010 Thm. 1.2):
    complete classification constraint ($q$ odd, $\mathrm{ord}(x) \ge 4$ even,
    $\rho(x) = -\mathrm{id}$) for simple Yetter–Drinfeld modules over $\mathrm{PSL}_2(\mathbb{F}_q)$
    ($q \ge 4$).
  - `alternating_simple_yd_nichols_collapse` (Andruskiewitsch–Fantino–Graña–Vendramin 2011,
    Thm. 1.1): complete simple Yetter–Drinfeld collapse over $\mathfrak{A}_n$ ($n \ge 5$).
- **Standard `@[megatheorem_corollary]` consequences**: arbitrary-fiber unipotent collapse on
  $\mathrm{SL}_2(q)$, $\mathrm{PSL}_2(q)$, and central-kernel $\mathrm{SL}_2(q)$-embeddings;
  non-collapse of the tetrahedral rack $\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}$; collapse for
  $\mathrm{PSL}_2(2^m)$ ($m \ge 2$), $\mathrm{PSL}_2(5)$, and groups isomorphic to $\mathfrak{A}_n$
  ($n \ge 5$); and the order-$4$, $\rho(x) = -\mathrm{id}$ survivor reduction for groups isomorphic
  to $\mathrm{PSL}_2(7)$.
- **Base-case (under standard Lean axioms) & sharpness witnesses**: non-centralizer cohomology of
  $-1$ on the
  tetrahedral class, active-locus unipotent collapse for $\mathfrak{S}_3$ at $p = 3$, real
  odd-order base cases in $\mathfrak{A}_5$, $\mathrm{PSL}_2(5)$, $\mathrm{PSL}_2(7)$,
  non-collapse witness on $\mathbb{Z}^\times$ at $p = 2$, and sharpness of $n \ge 5$ on
  $\mathfrak{A}_3$.
-/

@[expose] public section

open scoped Quandles TensorProduct

namespace NicholsAlgebra

/-- Local primality witness for `5`, used to form `GaloisField 5 1`. -/
local instance instFactPrimeFiveLieTwo : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Local primality witness for `7`, used to form `GaloisField 7 1`. -/
local instance instFactPrimeSevenLieTwo : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### 1. standard Lean axioms Definitions, Arbitrary-Fiber Upgrade, and Transport -/

section UnipotentCollapseDefs

universe u v w

/-- Group-level $p$-unipotent Yetter–Drinfeld Nichols collapse over $K$: for every nontrivial
$p$-unipotent element $u \in G$ and every finite-dimensional irreducible representation
$\rho : C_G(u) \to^* (W \simeq_K W)$, $\mathfrak{B}(M_G(u, \rho))$ is infinite-dimensional. -/
def HasUnipotentNicholsCollapse (K : Type u) (G : Type v) [Field K] [Group G] (p : ℕ) : Prop :=
  ∀ {u : G}, IsPUnipotentElem p u → u ≠ 1 →
    ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
      (ρ : Subgroup.centralizer ({u} : Set G) →* (W ≃ₗ[K] W)),
      IsIrreducibleCentralizerRep ρ →
      ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G u ρ))

lemma hasUnipotentNicholsCollapse_def (K : Type u) (G : Type v) [Field K] [Group G] (p : ℕ) :
    HasUnipotentNicholsCollapse K G p =
      ∀ {u : G}, IsPUnipotentElem p u → u ≠ 1 →
        ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
          (ρ : Subgroup.centralizer ({u} : Set G) →* (W ≃ₗ[K] W)),
          IsIrreducibleCentralizerRep ρ →
          ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G u ρ)) := rfl

@[simp, grind =]
lemma hasUnipotentNicholsCollapse_iff (K : Type u) (G : Type v) [Field K] [Group G] (p : ℕ) :
    HasUnipotentNicholsCollapse K G p ↔
      ∀ {u : G}, IsPUnipotentElem p u → u ≠ 1 →
        ∀ (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
          (ρ : Subgroup.centralizer ({u} : Set G) →* (W ≃ₗ[K] W)),
          IsIrreducibleCentralizerRep ρ →
          ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G u ρ)) := Iff.rfl

/-- Under standard Lean axioms, arbitrary-fiber upgrade: `HasUnipotentNicholsCollapse K G p`
forces
$\dim_K \mathfrak{B}(M_G(u, \rho)) = \infty$ for *every* nontrivial fiber $W$ (finite- or
infinite-dimensional, in any universe) and every representation $\rho$ of $C_G(u)$. -/
theorem not_finite_inducedYD_of_hasUnipotentNicholsCollapse
    {K : Type u} {G : Type v} {W : Type w} [Field K] [Group G] [AddCommGroup W] [Module K W]
    [Nontrivial W] {p : ℕ} (hcol : HasUnipotentNicholsCollapse K G p) {u : G}
    (hu : IsPUnipotentElem p u) (hu1 : u ≠ 1)
    (ρ : Subgroup.centralizer ({u} : Set G) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G u ρ)) := by
  by_cases hfinW : Module.Finite K W
  · obtain ⟨S, hS, hirrS⟩ := exists_irreducible_subrep_of_finite ρ
    have _ : Nontrivial S := hirrS.1
    let ρS : Subgroup.centralizer ({u} : Set G) →* (S ≃ₗ[K] S) :=
      { toFun := fun c ↦
          { toFun := fun s ↦ ⟨ρ c s.1, hS c s.2⟩
            invFun := fun s ↦ ⟨ρ c⁻¹ s.1, hS c⁻¹ s.2⟩
            left_inv := fun s ↦ Subtype.ext (by
              change (ρ c⁻¹ * ρ c) s.1 = s.1; rw [← map_mul, inv_mul_cancel, map_one]; rfl)
            right_inv := fun s ↦ Subtype.ext (by
              change (ρ c * ρ c⁻¹) s.1 = s.1; rw [← map_mul, mul_inv_cancel, map_one]; rfl)
            map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
            map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
        map_one' := by ext s; simp
        map_mul' := fun a b ↦ by ext s; simp }
    let W₀ : Type u := Fin (Module.finrank K S) → K
    let eS : S ≃ₗ[K] W₀ := (Module.finBasis K S).equivFun
    let ρ₀ : Subgroup.centralizer ({u} : Set G) →* (W₀ ≃ₗ[K] W₀) :=
      { toFun := fun c ↦ eS.symm.trans ((ρS c).trans eS)
        map_one' := by ext z; simp
        map_mul' := fun a b ↦ by ext z; simp [LinearEquiv.trans_apply] }
    have hirr₀ : IsIrreducibleCentralizerRep ρ₀ := by
      refine ⟨eS.symm.toEquiv.nontrivial, fun T hT ↦ ?_⟩
      rcases hirrS.2 (T.comap eS.toLinearMap) (fun c s hs ↦ by
        simpa [ρ₀, ρS] using hT c hs) with hbot | htop
      · left; rw [eq_bot_iff]; intro z hz
        have hm : eS.symm z ∈ T.comap eS.toLinearMap := by
          rw [Submodule.mem_comap, LinearEquiv.coe_coe, eS.apply_symm_apply]; exact hz
        rw [hbot, Submodule.mem_bot] at hm; simpa using congrArg eS hm
      · right; rw [eq_top_iff]; intro z _
        have hm : eS.symm z ∈ T.comap eS.toLinearMap := htop ▸ Submodule.mem_top
        rwa [Submodule.mem_comap, LinearEquiv.coe_coe, eS.apply_symm_apply] at hm
    have hinfS : ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G u ρS)) :=
      not_finite_inducedYDModule_of_subrep ρ₀ ρS eS.symm.toLinearMap eS.symm.injective
        (fun c z ↦ by simp [ρ₀]) (hcol hu hu1 W₀ ρ₀ hirr₀)
    exact not_finite_inducedYDModule_of_subrep ρS ρ S.subtype Subtype.val_injective
      (fun _ _ ↦ rfl) hinfS
  · intro hfin
    let f : W →ₗ[K] BraidedNicholsAlgebra K (InducedYDModule K G u ρ) :=
      (BraidedNicholsAlgebra.ι K (InducedYDModule K G u ρ)).comp
        (InducedYDModule.lsingle ρ ⟨u, self_mem_conjClass u⟩)
    exact hfinW (@FiniteDimensional.of_injective K W _ _ _
      (BraidedNicholsAlgebra K (InducedYDModule K G u ρ)) _ Algebra.toModule f
      (BraidedNicholsAlgebra.ι_injective.comp (RackModuleBraidedSpace.lsingle_injective _)) hfin)

/-- Group isomorphism invariance of `HasUnipotentNicholsCollapse`. -/
theorem HasUnipotentNicholsCollapse.of_mulEquiv {K : Type u} {G : Type v} {H : Type w} [Field K]
    [Group G] [Group H] {p : ℕ} (e : G ≃* H) (hG : HasUnipotentNicholsCollapse K G p) :
    HasUnipotentNicholsCollapse K H p := by
  intro u hu hu1 W _ _ _ ρ hirr hfinH
  have _ : Nontrivial W := hirr.1
  have hv_uni : IsPUnipotentElem p (e.symm u) := hu.of_mulEquiv e.symm
  have hv1 : e.symm u ≠ 1 := fun h1 ↦ hu1 (e.symm.injective (h1.trans (map_one e.symm).symm))
  have hfinG : Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K G (e.symm u) (ρ.comp (centralizerSymmMulEquiv e.symm u)))) :=
    (finite_inducedYDModule_of_mulEquiv_iff e.symm u ρ).mp hfinH
  exact not_finite_inducedYD_of_hasUnipotentNicholsCollapse hG hv_uni hv1 _ hfinG

end UnipotentCollapseDefs

/-! ### 2. standard Lean axioms Tetrahedral Cohomology, Real Odd-Order Base Cases, and
Sharpness Witnesses -/

section StandardAxiomsWitnesses

universe u v

/-- Over any characteristic-zero field $K$, the constant $-1$ scalar rack $2$-cocycle on the
tetrahedral class $\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}$ is not cohomologous to any centralizer
representation cocycle. -/
theorem not_isCohomologousToCentralizerCocycle_alt4ThreeCycle_neg_one
    (K : Type u) [Field K] [CharZero K] :
    ¬ IsCohomologousToCentralizerCocycle alt4ThreeCycle
        (fun (_ _ : conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle) ↦
          unitToLinearEquiv K (-(1 : Kˣ))) := by
  have heq : (fun (_ _ : conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle) ↦
      unitToLinearEquiv K (-(1 : Kˣ))) = fun _ _ ↦ LinearEquiv.neg K (M := K) := by
    ext _ _ c; simp
  rw [heq]
  exact not_isCohomologousToCentralizerCocycle_neg_of_odd_orderOf
    (by rw [orderOf_alt4ThreeCycle]; decide)

/-- Under standard Lean axioms, active-locus positive witness: over any algebraically closed
char-`0` field $K$,
$\mathfrak{S}_3$ unconditionally satisfies `HasUnipotentNicholsCollapse K _ 3`. -/
theorem hasUnipotentNicholsCollapse_perm_fin_three (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] :
    HasUnipotentNicholsCollapse K (Equiv.Perm (Fin 3)) 3 := by
  intro u hu hu1 W _ _ _ ρ hirr
  have hcases : u = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ u = Equiv.swap 1 2 * Equiv.swap 0 1 := by
    rcases hu with ⟨_, k, hk⟩
    have hdvd : orderOf u ∣ 6 := by
      have hcard : Nat.card (Equiv.Perm (Fin 3)) = 6 := by rw [Nat.card_eq_fintype_card]; decide
      exact hcard ▸ orderOf_dvd_natCard u
    have hk1 : k = 1 := by
      have hk_le : k ≤ 1 := by
        by_contra hgt
        obtain ⟨d, rfl⟩ : ∃ d, k = d + 2 := ⟨k - 2, by omega⟩
        have h9 : 9 ∣ 3 ^ (d + 2) := ⟨3 ^ d, by ring⟩
        exact absurd (h9.trans (hk ▸ hdvd)) (by decide)
      rcases Nat.eq_zero_or_pos k with rfl | _
      · exact absurd (orderOf_eq_one_iff.mp hk) hu1
      · omega
    have hu3 : u ^ 3 = 1 := by rw [← pow_orderOf_eq_one u, hk, hk1]; rfl
    have hfin_u : ∀ σ : Equiv.Perm (Fin 3), σ ^ 3 = 1 → σ ≠ 1 →
        σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨ σ = Equiv.swap 1 2 * Equiv.swap 0 1 := by decide
    exact hfin_u u hu3 hu1
  have _ : Nontrivial W := hirr.1
  have hodd : Odd (orderOf u) := by
    have hord3 : orderOf u = 3 := by
      have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
      rcases hcases with rfl | rfl <;> exact orderOf_eq_prime (by decide) (by decide)
    rw [hord3]; decide
  have hreal : ∃ t : Equiv.Perm (Fin 3), conjAct t u = u⁻¹ :=
    ⟨Equiv.swap 0 1, by rcases hcases with rfl | rfl <;> simp only [conjAct_apply] <;> decide⟩
  exact not_finite_inducedYDModule_of_odd_orderOf_real hu1 hodd hreal ρ

/-- Base case (under standard Lean axioms) for $\mathfrak{A}_5$: there is a nontrivial $\sigma \in
\mathfrak{A}_5$
whose induced Nichols algebras are unconditionally infinite-dimensional over any algebraically
closed char-`0` field. -/
theorem exists_unconditional_collapse_alternating_five (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ∃ σ : alternatingGroup (Fin 5), σ ≠ 1 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module K W] [Nontrivial W]
        (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin 5))) →* (W ≃ₗ[K] W)),
        ¬ Module.Finite K
          (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin 5)) σ ρ)) := by
  obtain ⟨σ, hσ1, hodd, hreal⟩ := exists_real_orderOf_five_alternating_five
  exact ⟨σ, hσ1, fun _ _ _ _ ρ ↦ not_finite_inducedYDModule_of_odd_orderOf_real hσ1 hodd hreal ρ⟩

/-- Base case (under standard Lean axioms) for $\mathrm{PSL}_2(\mathbb{F}_5)$: there is a nontrivial
$5$-unipotent
element $x \in \mathrm{PSL}_2(\mathbb{F}_5)$ whose induced Nichols algebras are unconditionally
infinite-dimensional over any algebraically closed char-`0` field. -/
theorem exists_unconditional_collapse_psl2_five (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ∃ x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1), x ≠ 1 ∧
      ∀ (W : Type u) [AddCommGroup W] [Module K W] [Nontrivial W]
        (ρ : Subgroup.centralizer
          ({x} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1))) →*
          (W ≃ₗ[K] W)),
        ¬ Module.Finite K (BraidedNicholsAlgebra K
          (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1))
            x ρ)) := by
  obtain ⟨x, hx1, hodd, hreal⟩ := exists_real_orderOf_five_psl2_five
  exact ⟨x, hx1, fun _ _ _ _ ρ ↦ not_finite_inducedYDModule_of_odd_orderOf_real hx1 hodd hreal ρ⟩

/-- Sharpness (under standard Lean axioms) witness for `HasUnipotentNicholsCollapse`: over any field
$K$,
$\mathbb{Z}^\times$ fails `HasUnipotentNicholsCollapse` at $p = 2$ because $-1$ with the sign
representation gives the $2$-dimensional exterior Nichols algebra. -/
theorem not_hasUnipotentNicholsCollapse_units_int_two (K : Type u) [Field K] :
    ¬ HasUnipotentNicholsCollapse K ℤˣ 2 := by
  rw [hasUnipotentNicholsCollapse_iff]; intro hall
  have hu : IsPUnipotentElem 2 (-1 : ℤˣ) :=
    (isPUnipotentElem_iff_exists_pow_eq_one (p := 2) (u := (-1 : ℤˣ))).mpr ⟨1, by decide⟩
  have hu1 : (-1 : ℤˣ) ≠ 1 := by decide
  let ρ : Subgroup.centralizer ({(-1 : ℤˣ)} : Set ℤˣ) →* (K ≃ₗ[K] K) :=
    { toFun := fun c ↦ if c.1 = 1 then LinearEquiv.refl K K else LinearEquiv.neg K
      map_one' := by simp; rfl
      map_mul' := fun a b ↦ by
        rcases Int.units_eq_one_or a.1 with ha | ha <;>
          rcases Int.units_eq_one_or b.1 with hb | hb <;>
          { ext x; simp [Subgroup.coe_mul, ha, hb] } }
  have hirr : IsIrreducibleCentralizerRep ρ :=
    ⟨inferInstance, fun S _ ↦ (isIrreducibleCentralizerRep_trivial K ℤˣ (-1)).2 S fun _ _ h ↦ h⟩
  let x₀ : conjClass ℤˣ (-1 : ℤˣ) := ⟨-1, self_mem_conjClass (-1 : ℤˣ)⟩
  have hx₀ : ∀ x : conjClass ℤˣ (-1 : ℤˣ), x = x₀ := fun x ↦ Subtype.ext (by
    have hx : x.1 ∈ ({(-1 : ℤˣ)} : Set ℤˣ) := conjClass_eq_singleton_of_commGroup (-1 : ℤˣ) ▸ x.2
    exact Set.mem_singleton_iff.mp hx)
  let eV : K ≃ₗ[K] InducedYDModule K ℤˣ (-1 : ℤˣ) ρ :=
    LinearEquiv.ofLinearMap (InducedYDModule.lsingle ρ x₀)
      ((Finsupp.lapply x₀).comp (RackModuleBraidedSpace.equivFinsupp _).toLinearMap)
      (RackModuleBraidedSpace.linearMap_ext fun x _ ↦ by
        rw [hx₀ x]
        change InducedYDModule.lsingle ρ x₀ (Finsupp.single x₀ _ x₀) = _
        rw [Finsupp.single_eq_same]; rfl)
      (LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lapply_apply,
          LinearEquiv.coe_coe]
        exact Finsupp.single_eq_same)
  refine hall hu hu1 K ρ hirr (finite_braidedNicholsAlgebra_of_rankOne_neg_one eV fun a b ↦ ?_)
  obtain ⟨r, rfl⟩ := eV.surjective a; obtain ⟨s, rfl⟩ := eV.surjective b
  change BraidedVectorSpace.braid (InducedYDModule.single ρ x₀ r ⊗ₜ[K]
    InducedYDModule.single ρ x₀ s) = _
  rw [RackModuleBraidedSpace.braid_single_tmul, hx₀ (x₀ ◃ x₀), conjCocycle_def]
  have hcoc : (conjCocycleAux (-1 : ℤˣ) x₀ x₀ : ℤˣ) = -1 := conjCocycleAux_self (-1 : ℤˣ)
  have hρ : ρ (conjCocycleAux (-1 : ℤˣ) x₀ x₀) s = -s := by
    change (if (conjCocycleAux (-1 : ℤˣ) x₀ x₀ : ℤˣ) = 1 then LinearEquiv.refl K K
      else LinearEquiv.neg K) s = -s
    rw [hcoc]; simp
  rw [hρ]
  change InducedYDModule.lsingle ρ x₀ (-s) ⊗ₜ[K] InducedYDModule.single ρ x₀ r = _
  rw [map_neg, TensorProduct.neg_tmul]; rfl

/-- Sharpness (under standard Lean axioms) witness for `5 ≤ n` in
`alternating_simple_yd_nichols_collapse`: in the
abelian alternating group $\mathfrak{A}_3$ ($n = 3$), the $3$-cycle $(0\;1\;2)$ equipped with a
primitive cube-root centralizer character yields a $3$-dimensional Nichols algebra
$K[x]/(x^3)$. -/
theorem exists_finite_inducedYD_alternating_three (K : Type u) [Field K] [CharZero K]
    [IsAlgClosed K] :
    ∃ (σ : alternatingGroup (Fin 3)), σ ≠ 1 ∧
      ∃ (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin 3))) →* (K ≃ₗ[K] K)),
        IsIrreducibleCentralizerRep ρ ∧
          Module.Finite K
            (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin 3)) σ ρ)) := by
  obtain ⟨ζ, hζ, hζ_ne⟩ := exists_cubeRoot_ne_one K
  have hζ0 : ζ ≠ 0 := fun h0 ↦ by rw [h0] at hζ; norm_num at hζ
  let σ : alternatingGroup (Fin 3) :=
    ⟨Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.Perm.mem_alternatingGroup.mpr (by decide)⟩
  have hσ1 : σ ≠ 1 := by decide
  have hσ2_1 : σ * σ ≠ 1 := by decide
  have hσ2_σ : σ * σ ≠ σ := by decide
  have hσ3 : σ * (σ * σ) = 1 := by decide
  have hσ3' : (σ * σ) * σ = 1 := by decide
  have hσ4 : (σ * σ) * (σ * σ) = σ := by decide
  have hcomm : ∀ a b : alternatingGroup (Fin 3), a * b = b * a := by decide
  let ζU : Kˣ := Units.mk0 ζ hζ0
  have hζU3 : ζU ^ (3 : ℕ) = 1 := Units.ext (by simpa [ζU] using hζ)
  have hζU3' : ζU * ζU * ζU = 1 := by simpa [pow_succ] using hζU3
  have hζU3'' : ζU * (ζU * ζU) = 1 := by rw [← mul_assoc, hζU3']
  let powChar : alternatingGroup (Fin 3) → ℕ := fun g ↦
    if g = 1 then 0 else if g = σ then 1 else 2
  have hpow_mul : ∀ x y : alternatingGroup (Fin 3),
      ζU ^ powChar (x * y) = ζU ^ powChar x * ζU ^ powChar y := by
    have hcases : ∀ x : alternatingGroup (Fin 3), x = 1 ∨ x = σ ∨ x = σ * σ := by decide
    intro x y
    rcases hcases x with rfl | rfl | rfl <;> rcases hcases y with rfl | rfl | rfl <;>
      simp only [powChar, one_mul, mul_one, hσ3, hσ3', hσ4, ↓reduceIte, hσ1, hσ2_1, hσ2_σ,
        pow_zero, pow_one, pow_two] <;>
      simp [hζU3', hζU3'', ← mul_assoc]
  let ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin 3))) →* (K ≃ₗ[K] K) :=
    { toFun := fun c ↦ unitToLinearEquiv K (ζU ^ powChar c.1)
      map_one' := by ext r; simp [powChar]
      map_mul' := fun a b ↦ by
        ext r
        have h := congrArg Units.val (hpow_mul a.1 b.1)
        simp only [Units.val_pow_eq_pow_val, Units.val_mul] at h
        change (ζU : K) ^ powChar (a.1 * b.1) * r =
          (ζU : K) ^ powChar a.1 * ((ζU : K) ^ powChar b.1 * r)
        rw [h, mul_assoc] }
  have hirr : IsIrreducibleCentralizerRep ρ :=
    ⟨inferInstance, fun S _ ↦ (isIrreducibleCentralizerRep_trivial K _ σ).2 S fun _ _ h ↦ h⟩
  let x₀ : conjClass (alternatingGroup (Fin 3)) σ := ⟨σ, self_mem_conjClass σ⟩
  have hx₀ : ∀ x : conjClass (alternatingGroup (Fin 3)) σ, x = x₀ := fun x ↦ Subtype.ext (by
    rcases x.2 with ⟨g, hg⟩
    rw [← hg, (conjAct_eq_self_iff_commute g σ).mpr (hcomm g σ)])
  let eV : K ≃ₗ[K] InducedYDModule K (alternatingGroup (Fin 3)) σ ρ :=
    LinearEquiv.ofLinearMap (InducedYDModule.lsingle ρ x₀)
      ((Finsupp.lapply x₀).comp (RackModuleBraidedSpace.equivFinsupp _).toLinearMap)
      (RackModuleBraidedSpace.linearMap_ext fun x _ ↦ by
        rw [hx₀ x]
        change InducedYDModule.lsingle ρ x₀ (Finsupp.single x₀ _ x₀) = _
        rw [Finsupp.single_eq_same]; rfl)
      (LinearMap.ext fun _ ↦ by
        simp only [LinearMap.comp_apply, LinearMap.id_apply, Finsupp.lapply_apply,
          LinearEquiv.coe_coe]
        exact Finsupp.single_eq_same)
  refine ⟨σ, hσ1, ρ, hirr, ?_⟩
  let b : Module.Basis (Fin 1) K (InducedYDModule K (alternatingGroup (Fin 3)) σ ρ) :=
    (Module.Basis.singleton (Fin 1) K).map eV
  let q : Matrix (Fin 1) (Fin 1) K := Matrix.of fun _ _ ↦ ζ
  have hdiag : IsDiagonalBraiding b q := fun i j ↦ by
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp only [b, q, Module.Basis.map_apply, Module.Basis.singleton_apply, Matrix.of_apply]
    change BraidedVectorSpace.braid (InducedYDModule.single ρ x₀ 1 ⊗ₜ[K]
      InducedYDModule.single ρ x₀ 1) = ζ • (InducedYDModule.single ρ x₀ 1 ⊗ₜ[K]
        InducedYDModule.single ρ x₀ 1)
    rw [RackModuleBraidedSpace.braid_single_tmul, hx₀ (x₀ ◃ x₀), conjCocycle_def]
    have hcoc : (conjCocycleAux σ x₀ x₀ : alternatingGroup (Fin 3)) = σ := conjCocycleAux_self σ
    have hρ1 : ρ (conjCocycleAux σ x₀ x₀) (1 : K) = ζ := by
      change (ζU ^ powChar (conjCocycleAux σ x₀ x₀ : alternatingGroup (Fin 3)) : K) * 1 = ζ
      rw [hcoc]; simp [powChar, hσ1, ζU]
    rw [hρ1]
    conv_lhs => rw [show ζ = ζ • (1 : K) by simp]
    change InducedYDModule.lsingle ρ x₀ (ζ • (1 : K)) ⊗ₜ[K] _ = _
    rw [map_smul, TensorProduct.smul_tmul']; rfl
  rw [finite_braidedNicholsAlgebra_iff_finite_diagonal b q hdiag]
  have hord : quantumTruncOrder (q 0 0) = (3 : ℕ) := by
    have _ : Fact (Nat.Prime 3) := ⟨by decide⟩
    have hprim : IsPrimitiveRoot ζ 3 :=
      { pow_eq_one := hζ
        dvd_of_pow_eq_one := fun l hl ↦ by
          have hd := orderOf_dvd_of_pow_eq_one hl
          rwa [orderOf_eq_prime hζ hζ_ne] at hd }
    simpa [q] using hprim.quantumTruncOrder_eq (by decide)
  exact finite_of_quantumTruncOrder_eq_coe hord

end StandardAxiomsWitnesses

/-! ### 3. Canonical Megatheorems for $\mathrm{SL}_2$, $\mathrm{PSL}_2$, and $\mathfrak{A}_n$ -/

section Megatheorems

/-- **Freyre–Graña–Vendramin unipotent Nichols algebra collapse theorem for $\mathrm{SL}_2(q)$ and
$\mathrm{PSL}_2(q)$** (Freyre–Graña–Vendramin, *J. Math. Phys.* 48 (2007), 123513, Prop. 3.1/3.6,
Lem. 3.7; *J. Algebra Appl.* 9 (2010), 195–208, Lem. 2.2): over any algebraically closed char-`0`
field $K$, whenever $q = p^m \notin \{2, 3\}$, both $\mathrm{SL}_2(\mathbb{F}_q)$ and
$\mathrm{PSL}_2(\mathbb{F}_q)$ satisfy $p$-unipotent Yetter–Drinfeld Nichols collapse. -/
theorem lieTwo_unipotent_nichols_collapse.{u}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m) :
    HasUnipotentNicholsCollapse K (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) p ∧
      HasUnipotentNicholsCollapse K
        (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) p :=
  ⟨fun hu hu1 W _ _ _ ρ hirr ↦ not_finite_inducedYD_sl2_unipotent K p m hp hu hu1 W ρ hirr,
   fun hu hu1 W _ _ _ ρ hirr ↦ not_finite_inducedYD_psl2_unipotent K p m hp hu hu1 W ρ hirr⟩

/-- **Heckenberger–Lochmann–Vendramin tetrahedral $-1$-cocycle Nichols algebra theorem**
(Heckenberger–Lochmann–Vendramin, *Transform. Groups* 17 (2012), 157–194, Prop. 36): over any
algebraically closed char-`0` field $K$, the Nichols algebra of the $4$-element tetrahedral
conjugation rack $\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}$ at constant scalar cocycle $q = -1$ is
finite-dimensional of dimension $72$. -/
theorem tetrahedral_neg_one_nichols_finite.{u}
    (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    Module.Finite K (BraidedNicholsAlgebra K
      (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle)
        (fun _ _ ↦ -(1 : Kˣ)))) ∧
      Module.finrank K (BraidedNicholsAlgebra K
        (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle)
          (fun _ _ ↦ -(1 : Kˣ)))) = 72 := by
  have _ : IsAlgClosed K := inferInstance
  exact tetrahedral_neg_one_nichols_finite_of_charZero K

/-- **Freyre–Graña–Vendramin classification of finite-dimensional simple Yetter–Drinfeld Nichols
algebras over $\mathrm{PSL}_2(q)$** (Freyre–Graña–Vendramin, *J. Math. Phys.* 48 (2007), Thm. 1.1;
*J. Algebra Appl.* 9 (2010), Thm. 1.2): over any algebraically closed char-`0` field $K$, for
every prime power $q = p^m \ge 4$ (`IsLieTwoCollapseFieldParam p m`), if
$x \in \mathrm{PSL}_2(\mathbb{F}_q)$ ($x \neq 1$) and an irreducible finite-dimensional
centralizer representation $\rho$ yield a finite-dimensional Nichols algebra
$\mathfrak{B}(M_{\mathrm{PSL}_2(\mathbb{F}_q)}(x, \rho))$, then $q$ is odd,
$\mathrm{ord}(x) \ge 4$ is even, and $\rho(x) = -\mathrm{id}_W$. -/
theorem psl2_simple_yd_nichols_classification.{u}
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)} (hx : x ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({x} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ)
    (hfin : Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) x ρ))) :
    Odd (p ^ m) ∧ Even (orderOf x) ∧ 4 ≤ orderOf x ∧
      ∀ w : W, ρ ⟨x, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by subst h; rfl⟩ w = -w :=
  psl2_simple_yd_nichols_classification_proof p m hp hx W ρ hirr hfin

/-- **Andruskiewitsch–Fantino–Graña–Vendramin simple alternating group Nichols collapse theorem**
(Andruskiewitsch–Fantino–Graña–Vendramin, *Ann. Mat. Pura Appl.* 190 (2011), 225–245, Thm. 1.1):
over any algebraically closed char-`0` field $K$ and for every $n \ge 5$, every non-identity
$\sigma \in \mathfrak{A}_n$ and finite-dimensional irreducible centralizer representation $\rho$
has infinite-dimensional Nichols algebra $\mathfrak{B}(M_{\mathfrak{A}_n}(\sigma, \rho))$. -/
theorem alternating_simple_yd_nichols_collapse.{u}
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    (n : ℕ) (hn : 5 ≤ n) {σ : alternatingGroup (Fin n)} (hσ : σ ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer ({σ} : Set (alternatingGroup (Fin n))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K (alternatingGroup (Fin n)) σ ρ)) :=
  alternating_simple_yd_nichols_collapse_proof n hn hσ W ρ hirr

end Megatheorems

/-! ### 4. Standard `@[megatheorem_corollary]` Consequences -/

section Corollaries

universe u v w

/-- Arbitrary-fiber $p$-unipotent collapse for $\mathrm{SL}_2(\mathbb{F}_{p^m})$
($p^m \notin \{2, 3\}$). -/
theorem not_finite_sl2_unipotent
    {K : Type u} {W : Type w} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [Nontrivial W]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {u : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)} (hu : IsPUnipotentElem p u)
    (hu1 : u ≠ 1)
    (ρ : Subgroup.centralizer
      ({u} : Set (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)) u ρ)) :=
  not_finite_inducedYD_of_hasUnipotentNicholsCollapse
    (lieTwo_unipotent_nichols_collapse K p m hp).1 hu hu1 ρ

/-- Arbitrary-fiber $p$-unipotent collapse for $\mathrm{PSL}_2(\mathbb{F}_{p^m})$
($p^m \notin \{2, 3\}$). -/
theorem not_finite_psl2_unipotent
    {K : Type u} {W : Type w} [Field K] [CharZero K] [IsAlgClosed K]
    [AddCommGroup W] [Module K W] [Nontrivial W]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    {u : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)}
    (hu : IsPUnipotentElem p u) (hu1 : u ≠ 1)
    (ρ : Subgroup.centralizer
      ({u} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m))) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField p m)) u ρ)) :=
  not_finite_inducedYD_of_hasUnipotentNicholsCollapse
    (lieTwo_unipotent_nichols_collapse K p m hp).2 hu hu1 ρ

/-- Central-kernel rank-one subgroup transfer: for any homomorphism
$\varphi : \mathrm{SL}_2(\mathbb{F}_{p^m}) \to^* G$ ($p^m \notin \{2, 3\}$) with
$\ker \varphi \le Z(\mathrm{SL}_2(\mathbb{F}_{p^m}))$, every nontrivial $p$-unipotent
$u \in \mathrm{SL}_2(\mathbb{F}_{p^m})$ and nontrivial representation $\rho$ of
$C_G(\varphi(u))$ has infinite-dimensional Nichols algebra $\mathfrak{B}(M_G(\varphi(u), \rho))$.
-/
theorem not_finite_map_sl2_unipotent
    {K : Type u} {G : Type v} {W : Type w} [Field K] [CharZero K] [IsAlgClosed K]
    [Group G] [AddCommGroup W] [Module K W] [Nontrivial W]
    (p m : ℕ) [Fact p.Prime] (hp : IsLieTwoCollapseFieldParam p m)
    (φ : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m) →* G)
    (hker : φ.ker ≤ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)))
    {u : Matrix.SpecialLinearGroup (Fin 2) (GaloisField p m)} (hu : IsPUnipotentElem p u)
    (hu1 : u ≠ 1)
    (ρ : Subgroup.centralizer ({φ u} : Set G) →* (W ≃ₗ[K] W)) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K G (φ u) ρ)) := by
  let _ : CharP (GaloisField p m) p :=
    (Algebra.charP_iff (ZMod p) (GaloisField p m) p).mp inferInstance
  have hφu1 : φ u ≠ 1 := map_ne_one_of_ker_le_center_sl2 φ hker hu hu1
  let v : φ.range := ⟨φ u, ⟨u, rfl⟩⟩
  have hv1 : v ≠ 1 := fun h1 ↦ hφu1 (congrArg Subtype.val h1)
  have hv_uni : IsPUnipotentElem p v := by
    have hmap : IsPUnipotentElem p (φ.rangeRestrict u) := hu.map φ.rangeRestrict
    exact hmap
  refine not_finite_inducedYDModule_of_subgroup φ.range v ρ ?_
  rcases exists_mulEquiv_sl2_or_psl2_of_ker_le_center φ hker with ⟨e, _⟩ | ⟨e, _⟩
  · exact not_finite_inducedYD_of_hasUnipotentNicholsCollapse
      (HasUnipotentNicholsCollapse.of_mulEquiv e
        (lieTwo_unipotent_nichols_collapse K p m hp).1) hv_uni hv1 _
  · exact not_finite_inducedYD_of_hasUnipotentNicholsCollapse
      (HasUnipotentNicholsCollapse.of_mulEquiv e
        (lieTwo_unipotent_nichols_collapse K p m hp).2) hv_uni hv1 _

/-- Finite-dimensionality of the tetrahedral $-1$-cocycle Nichols algebra. -/
theorem finite_alt4ThreeCycle_neg_one (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    Module.Finite K (BraidedNicholsAlgebra K
      (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle)
        (fun _ _ ↦ -(1 : Kˣ)))) :=
  (tetrahedral_neg_one_nichols_finite K).1

/-- Exact dimension $72$ of the tetrahedral $-1$-cocycle Nichols algebra. -/
theorem finrank_alt4ThreeCycle_neg_one (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    Module.finrank K (BraidedNicholsAlgebra K
      (RackBraidedSpace K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle)
        (fun _ _ ↦ -(1 : Kˣ)))) = 72 :=
  (tetrahedral_neg_one_nichols_finite K).2

/-- The tetrahedral $3$-unipotent conjugacy class $\mathcal{O}_{(0\;1\;2)}^{\mathfrak{A}_4}$ does
not collapse as an abstract rack over an algebraically closed char-`0` field $K$. -/
theorem not_collapsesRack_alt4ThreeCycle (K : Type u) [Field K] [CharZero K] [IsAlgClosed K] :
    ¬ CollapsesRack K (conjClass (alternatingGroup (Fin 4)) alt4ThreeCycle) :=
  fun hcol ↦ hcol K (scalarToOpCocycle K fun _ _ ↦ -(1 : Kˣ)) (finite_alt4ThreeCycle_neg_one K)

/-- Complete simple Yetter–Drinfeld collapse over $\mathrm{PSL}_2(\mathbb{F}_{2^m})$ ($m \ge 2$). -/
theorem not_finite_psl2_even
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K] {m : ℕ} (hm : 2 ≤ m)
    {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 m)} (hx : x ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({x} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 m))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 2 m)) x ρ)) := by
  have h4le : 4 ≤ 2 ^ m := calc
    4 = 2 ^ 2 := rfl
    _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
  have hval : IsLieTwoCollapseFieldParam 2 m :=
    isLieTwoCollapseFieldParam_iff_four_le.mpr ⟨Nat.prime_two, by omega, h4le⟩
  intro hfin
  obtain ⟨hodd, _⟩ := psl2_simple_yd_nichols_classification 2 m hval hx W ρ hirr hfin
  rcases hodd with ⟨k, hk⟩
  rcases dvd_pow_self 2 (by omega : m ≠ 0) with ⟨r, hr⟩
  omega

/-- Complete simple Yetter–Drinfeld collapse over $\mathrm{PSL}_2(\mathbb{F}_5)$. -/
theorem not_finite_psl2_five
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {x : Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1)} (hx : x ≠ 1)
    (W : Type u) [AddCommGroup W] [Module K W] [Module.Finite K W]
    (ρ : Subgroup.centralizer
      ({x} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1))) →* (W ≃ₗ[K] W))
    (hirr : IsIrreducibleCentralizerRep ρ) :
    ¬ Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 5 1)) x ρ)) := by
  intro hfin
  obtain ⟨_, heven, hge4, _⟩ :=
    psl2_simple_yd_nichols_classification 5 1 isLieTwoCollapseFieldParam_five_one hx W ρ hirr hfin
  exact not_even_orderOf_ge_four_psl2_five x ⟨heven, hge4⟩

private lemma exists_transported_inducedYD_finite {K : Type u} {G : Type v} {H : Type*}
    {V : Type w} [Field K] [Group G] [Group H] [AddCommGroup V] [Module K V] [Module.Finite K V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    (e : G ≃* H) {g : G} (hirr : IsIrreducibleCentralizerRep (centralizerRep K G V g))
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    ∃ (W₀ : Type u) (_ : AddCommGroup W₀) (_ : Module K W₀) (_ : Module.Finite K W₀)
      (eW : TauCeti.Comodule.weightSpace K G V g ≃ₗ[K] W₀)
      (ρH : Subgroup.centralizer ({e g} : Set H) →* (W₀ ≃ₗ[K] W₀)),
      IsIrreducibleCentralizerRep ρH ∧
        (∀ (c : Subgroup.centralizer ({e g} : Set H)) (w : TauCeti.Comodule.weightSpace K G V g),
          ρH c (eW w) = eW (centralizerRep K G V g (centralizerSymmMulEquiv e g c) w)) ∧
        Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K H (e g) ρH)) := by
  let _ : Nontrivial (TauCeti.Comodule.weightSpace K G V g) := hirr.1
  let W₀ : Type u := Fin (Module.finrank K (TauCeti.Comodule.weightSpace K G V g)) → K
  let eW : TauCeti.Comodule.weightSpace K G V g ≃ₗ[K] W₀ := (Module.finBasis K _).equivFun
  let ψ := centralizerSymmMulEquiv e g
  let ρH : Subgroup.centralizer ({e g} : Set H) →* (W₀ ≃ₗ[K] W₀) :=
    { toFun := fun c ↦ eW.symm.trans ((centralizerRep K G V g (ψ c)).trans eW)
      map_one' := by ext z; simp [ψ]
      map_mul' := fun a b ↦ by ext z; simp [ψ, LinearEquiv.trans_apply] }
  have hirrH : IsIrreducibleCentralizerRep ρH := by
    refine ⟨eW.symm.toEquiv.nontrivial, fun S hS ↦ ?_⟩
    rcases hirr.2 (S.comap eW.toLinearMap) (fun c w hw ↦ by
      let cH : Subgroup.centralizer ({e g} : Set H) :=
        ⟨e c.1, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by
          rw [Set.mem_singleton_iff.mp hm]
          simpa [map_mul] using congrArg e (Subgroup.mem_centralizer_iff.mp c.2 g rfl)⟩
      have hψc : ψ cH = c := Subtype.ext (e.symm_apply_apply c.1)
      simpa [ρH, hψc] using hS cH hw) with hbot | htop
    · left; rw [eq_bot_iff]; intro z hz
      have hm : eW.symm z ∈ S.comap eW.toLinearMap := by
        rw [Submodule.mem_comap, LinearEquiv.coe_coe, eW.apply_symm_apply]; exact hz
      rw [hbot, Submodule.mem_bot] at hm; simpa using congrArg eW hm
    · right; rw [eq_top_iff]; intro z _
      have hm : eW.symm z ∈ S.comap eW.toLinearMap := htop ▸ Submodule.mem_top
      rwa [Submodule.mem_comap, LinearEquiv.coe_coe, eW.apply_symm_apply] at hm
  have hfinG : Module.Finite K
      (BraidedNicholsAlgebra K (InducedYDModule K G g (centralizerRep K G V g))) := by
    let _ := YetterDrinfeldModule.toBraidedVectorSpace K G V
    by_contra hinf
    exact not_finite_of_injective_braided (isBraidedLinearMap_inducedEmbed g)
      (inducedEmbed_injective g) hinf hfin
  have hfinH₁ : Module.Finite K (BraidedNicholsAlgebra K
      (InducedYDModule K H (e g) ((centralizerRep K G V g).comp ψ))) :=
    (finite_inducedYDModule_of_mulEquiv_iff e g (centralizerRep K G V g)).mp hfinG
  have hfinH : Module.Finite K (BraidedNicholsAlgebra K (InducedYDModule K H (e g) ρH)) := by
    by_contra hinf
    exact not_finite_inducedYDModule_of_subrep ρH ((centralizerRep K G V g).comp ψ)
      eW.symm.toLinearMap eW.symm.injective (fun c z ↦ by simp [ρH, ψ]) hinf hfinH₁
  exact ⟨W₀, inferInstance, inferInstance, inferInstance, eW, ρH, hirrH,
    fun c w ↦ by simp [ρH, ψ], hfinH⟩

/-- Complete Yetter–Drinfeld Nichols algebra collapse for any group $G \simeq^* \mathfrak{A}_n$
($n \ge 5$, including $\mathrm{PSL}_2(4) \simeq \mathrm{PSL}_2(5) \simeq \mathfrak{A}_5$). -/
@[megatheorem_corollary]
theorem not_finite_yd_of_mulEquiv_alternating
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type v} [Group G] {n : ℕ} (hn : 5 ≤ n) (e : G ≃* alternatingGroup (Fin n))
    (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V] :
    ¬ Module.Finite K (YDNicholsAlgebra K G V) := by
  have _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have hSimpA : IsSimpleGroup (alternatingGroup (Fin n)) :=
    alternatingGroup.isSimpleGroup (by simp; omega)
  let _ : Nontrivial G := e.toEquiv.nontrivial
  have _ : IsSimpleGroup G := ⟨fun N hN ↦ by
    have _ : (N.map e.toMonoidHom).Normal := hN.map e.toMonoidHom e.surjective
    rcases hSimpA.eq_bot_or_eq_top_of_normal (N.map e.toMonoidHom) with hbot | htop
    · left; rw [eq_bot_iff]; intro g hg
      have hm : e g ∈ (⊥ : Subgroup (alternatingGroup (Fin n))) := hbot ▸ ⟨g, hg, rfl⟩
      exact Subgroup.mem_bot.mpr (e.injective ((Subgroup.mem_bot.mp hm).trans e.map_one.symm))
    · right; rw [eq_top_iff]; intro g _
      obtain ⟨h, hh, heq⟩ : e g ∈ N.map e.toMonoidHom := htop ▸ Subgroup.mem_top _
      exact e.injective heq ▸ hh⟩
  have hNotCommA : ¬ IsMulCommutative (alternatingGroup (Fin n)) := by
    rw [alternatingGroup.isMulCommutative_iff_card_le_three, Nat.card_fin]; omega
  have hNotCommG : ¬ IsMulCommutative G := fun hc ↦
    hNotCommA ⟨⟨fun a b ↦ e.symm.injective (by simp [map_mul, hc.is_comm.comm])⟩⟩
  intro hfin
  obtain ⟨g, hg1, hirr, _⟩ := exists_inducedYD_of_isSimpleGroup_of_finite_nichols hNotCommG V hfin
  have hσ1 : e g ≠ 1 := fun h1 ↦ hg1 (e.injective (h1.trans e.map_one.symm))
  obtain ⟨W₀, _, _, _, _, ρH, hirrH, _, hfinH⟩ := exists_transported_inducedYD_finite e hirr hfin
  exact alternating_simple_yd_nichols_collapse n hn hσ1 W₀ ρH hirrH hfinH

/-- Order-$4$ survivor reduction for any simple group $G \simeq^* \mathrm{PSL}_2(\mathbb{F}_7)$
(including $\mathrm{PSL}_3(\mathbb{F}_2) \simeq \mathrm{PSL}_2(\mathbb{F}_7)$): every
finite-dimensional nontrivial Yetter–Drinfeld module with finite-dimensional Nichols algebra is
isomorphic via `inducedEmbed` to $M_G(x, \rho_{V, x})$ for some $x \in G$ of order $4$ with
$\rho_{V, x}(x) = -\mathrm{id}_{V_x}$. -/
@[megatheorem_corollary]
theorem exists_orderOf_four_neg_id_of_mulEquiv_psl2_seven
    {K : Type u} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type v} [Group G] [IsSimpleGroup G]
    (e : G ≃* Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1))
    (V : Type w) [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V]
    [Module (MonoidAlgebra K G) V] [IsScalarTower K (MonoidAlgebra K G) V]
    [TauCeti.Comodule K (MonoidAlgebra K G) V] [YetterDrinfeldModule K G V]
    (hfin : Module.Finite K (YDNicholsAlgebra K G V)) :
    ∃ x : G, orderOf x = 4 ∧ IsIrreducibleCentralizerRep (centralizerRep K G V x) ∧
      Function.Bijective (inducedEmbed K G V x) ∧
      ∀ w : TauCeti.Comodule.weightSpace K G V x,
        centralizerRep K G V x ⟨x, Subgroup.mem_centralizer_iff.mpr fun _ h ↦ by subst h; rfl⟩ w =
          -w := by
  have _ : Finite G := Finite.of_equiv _ e.symm.toEquiv
  have hNotCommG : ¬ IsMulCommutative G := fun hc ↦
    not_isMulCommutative_psl2 (GaloisField 7 1)
      ⟨⟨fun a b ↦ e.symm.injective (by simp [map_mul, hc.is_comm.comm])⟩⟩
  obtain ⟨x, hx1, hirr, hbij⟩ :=
    exists_inducedYD_of_isSimpleGroup_of_finite_nichols hNotCommG V hfin
  have hy1 : e x ≠ 1 := fun h1 ↦ hx1 (e.injective (h1.trans e.map_one.symm))
  obtain ⟨W₀, _, _, _, eW, ρy, hirry, hcompat, hfin_y⟩ :=
    exists_transported_inducedYD_finite e hirr hfin
  obtain ⟨_, heven, hge4, hneg⟩ := psl2_simple_yd_nichols_classification 7 1
    isLieTwoCollapseFieldParam_seven_one hy1 W₀ ρy hirry hfin_y
  have hord_x : orderOf x = 4 := by
    rw [← e.orderOf_eq x]; exact orderOf_eq_four_of_even_ge_four_psl2_seven heven hge4
  refine ⟨x, hord_x, hirr, hbij, fun w ↦ ?_⟩
  let yC : Subgroup.centralizer
      ({e x} : Set (Matrix.ProjectiveSpecialLinearGroup (Fin 2) (GaloisField 7 1))) :=
    ⟨e x, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by subst hm; rfl⟩
  have hψy : centralizerSymmMulEquiv e x yC =
      ⟨x, Subgroup.mem_centralizer_iff.mpr fun _ hm ↦ by subst hm; rfl⟩ :=
    Subtype.ext (e.symm_apply_apply x)
  apply eW.injective
  rw [map_neg, ← hneg (eW w), hcompat yC w, hψy]

end Corollaries

end NicholsAlgebra
