/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Duality
public import PaperLib.AlgebraicTopology.Cohomology.BoundedCohomology.Quasimorphism
public import TauCeti.AlgebraicTopology.ClassifyingSpace.Basic
public import TauCeti.AlgebraicTopology.Singular.Coinvariants
public import TauCeti.GroupTheory.Amenable.Discrete

import TauCeti.AlgebraicTopology.ClassifyingSpace.Contractible
import TauCeti.GroupTheory.Amenable.Abelian

/-!
# Amenable Vanishing, Quotient Covering Transfer, and Simplicial Volume of Aspherical Covers

Final-coordinate averaging by a left-invariant mean on a discrete group $G$ contracts
$C_b^\bullet(G; \mathbb{R})$ ($H_b^n(G; \mathbb{R}) = 0$ for $n \ge 1$, additivity of homogeneous
quasimorphisms). On quotient $G$-covers $p \colon E \to B$, orbit trivializations induce a canonical
$1$-Lipschitz $\Theta_p^n \colon H_b^n(G; V) \to H_b^n(B; V)$, and deck averaging splits $p^*$
isometrically for discrete amenable $G$, giving $H_b^n = 0$ ($n \ge 1$) and $\|M\| = 0$.

## Main declarations

* `PaperLib.groupCohomology.invariantMeanHomotopy`,
  `PaperLib.groupCohomology.exists_coboundary_le_of_amenable`,
  `PaperLib.groupCohomology.isZero_boundedGroupCohomology_of_amenable`
  (and finite/commutative corollaries),
  `PaperLib.Group.IsHomogeneousQuasimorphism.apply_commutator_eq_zero_of_amenable`.
* `PaperLib.MulAction.IsEquivariantOrbitTrivialization`,
  `PaperLib.MulAction.intAddRealOrbitTrivialization`,
  `PaperLib.IsQuotientCoveringMap.equivariantOrbitTrivialization`,
  `PaperLib.IsQuotientCoveringMap.orbitLiftCochain`,
  `PaperLib.IsQuotientCoveringMap.orbitPullbackCochains`,
  `PaperLib.IsQuotientCoveringMap.orbitPullbackCohomology`,
  `PaperLib.BoundedCohomology.classifyingSpaceOrbitPullbackCohomology`.
* `PaperLib.IsQuotientCoveringMap.deckTransferCochain`,
  `PaperLib.IsQuotientCoveringMap.deckTransferCochains`,
  `PaperLib.IsQuotientCoveringMap.deckTransferCohomology`,
  `PaperLib.IsQuotientCoveringMap.boundedSingularCohomologySeminorm_map_of_amenable`,
  `PaperLib.IsQuotientCoveringMap.isZero_boundedSingularCohomology_of_contractible_of_amenable`,
  `PaperLib.BoundedCohomology.isZero_boundedSingularCohomology_classifyingSpace_of_amenable`,
  `PaperLib.HomologicalOrientation.simplicialVolume_eq_zero_of_amenable_contractible_cover`.

## References

* M. Gromov, *Volume and bounded cohomology*, Inst. Hautes Études Sci. Publ. Math. 56 (1982),
  5–99.
* R. Frigerio, *Bounded cohomology of discrete groups*, Math. Surveys Monogr. 227, Amer. Math.
  Soc., Providence, RI, 2017.
-/

public section
noncomputable section
open CategoryTheory Limits AlgebraicTopology Module TauCeti.TopCat
open scoped Simplicial BoundedContinuousFunction
universe u

namespace PaperLib

/-! ### 1. Discrete Invariant Mean Evaluation on Bounded Functions -/

private def mkDiscreteBCF {α : Type*} [TopologicalSpace α] [DiscreteTopology α] (ψ : α → ℝ)
    (C : ℝ) (hC : ∀ x, |ψ x| ≤ C) : α →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete ψ C fun x ↦
    Real.norm_eq_abs (ψ x) ▸ hC x

@[simp] private lemma mkDiscreteBCF_apply {α : Type*} [TopologicalSpace α] [DiscreteTopology α]
    (ψ : α → ℝ) (C : ℝ) (hC : ∀ x, |ψ x| ≤ C) (x : α) : mkDiscreteBCF ψ C hC x = ψ x := rfl

section DiscreteMeanHelper
variable {G : Type*} [_root_.Group G] [TopologicalSpace G] [DiscreteTopology G]

private def bcfMean (m : TauCeti.Mean G) : (G →ᵇ ℝ) →ₗ[ℝ] ℝ :=
  (TauCeti.Mean.boundedContinuousFunctionEquiv G m).1.toLinearMap

private lemma bcfMean_eq (m : TauCeti.Mean G) (f : G →ᵇ ℝ) :
    bcfMean m f = m ((TauCeti.UCB.discreteAlgEquiv G).symm f) :=
  TauCeti.Mean.boundedContinuousFunctionEquiv_apply m f

private lemma bcfMean_const (m : TauCeti.Mean G) (c : ℝ) :
    bcfMean m (BoundedContinuousFunction.const G c) = c := by
  have hc : BoundedContinuousFunction.const G c = c • (1 : G →ᵇ ℝ) := by
    ext x; simp [smul_eq_mul]
  rw [hc, map_smul, smul_eq_mul,
    show bcfMean m 1 = 1 from (TauCeti.Mean.boundedContinuousFunctionEquiv G m).2, mul_one]

private lemma abs_bcfMean_le (m : TauCeti.Mean G) (f : G →ᵇ ℝ) {C : ℝ} (hf : ∀ x, |f x| ≤ C) :
    |bcfMean m f| ≤ C := by
  rw [bcfMean_eq, abs_le]
  exact ⟨m.le_apply_of_forall_le fun x ↦ by
      rw [TauCeti.UCB.coe_discreteAlgEquiv_symm]; exact neg_le_of_abs_le (hf x),
    m.apply_le_of_forall_le fun x ↦ by
      rw [TauCeti.UCB.coe_discreteAlgEquiv_symm]; exact (le_abs_self _).trans (hf x)⟩

private lemma bcfMean_leftMul {m : TauCeti.Mean G} (hm : m.IsLeftInvariant) (f : G →ᵇ ℝ)
    (h : G) : bcfMean m (f.compContinuous (ContinuousMap.mulLeft h)) = bcfMean m f := by
  simpa [bcfMean] using
    (TauCeti.Mean.isLeftInvariant_iff_boundedContinuousFunction m).1 hm h⁻¹ f
end DiscreteMeanHelper

/-! ### 2. Invariant-Mean Contracting Homotopy and Amenable Group Vanishing -/

namespace groupCohomology
open _root_.groupCohomology

section FinSnocContract
variable {α : Type*} {k : ℕ}

private lemma contractNth_snoc_castSucc_castSucc (op : α → α → α) (g : Fin (k + 1) → α) (x : α)
    (j : Fin k) :
    Fin.contractNth j.castSucc.castSucc op (Fin.snoc (α := fun _ ↦ α) g x) =
      Fin.snoc (α := fun _ ↦ α) (Fin.contractNth j.castSucc op g) x := by
  ext m; refine Fin.lastCases ?_ (fun i ↦ ?_) m
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ (by simp), Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
  · rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
    · rw [Fin.snoc_castSucc, Fin.contractNth_apply_of_lt _ _ _ _ hlt,
        Fin.contractNth_apply_of_lt _ _ _ _ (by simpa using hlt), Fin.snoc_castSucc]
    · rw [Fin.snoc_castSucc, Fin.contractNth_apply_of_eq _ _ _ _ heq,
        Fin.contractNth_apply_of_eq _ _ _ _ (by simpa using heq), Fin.snoc_castSucc,
        ← Fin.castSucc_succ, Fin.snoc_castSucc]
    · rw [Fin.snoc_castSucc, Fin.contractNth_apply_of_gt _ _ _ _ hgt,
        Fin.contractNth_apply_of_gt _ _ _ _ (by simpa using hgt), ← Fin.castSucc_succ,
        Fin.snoc_castSucc]

private lemma contractNth_snoc_castSucc_last (op : α → α → α) (g : Fin (k + 1) → α) (x : α) :
    Fin.contractNth (Fin.last k).castSucc op (Fin.snoc (α := fun _ ↦ α) g x) =
      Fin.snoc (α := fun _ ↦ α) (Fin.init g) (op (g (Fin.last k)) x) := by
  ext m; refine Fin.lastCases ?_ (fun _ ↦ ?_) m
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ (by simp), Fin.snoc_castSucc, Fin.succ_last,
      Fin.snoc_last, Fin.snoc_last]
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ (by simp), Fin.snoc_castSucc, Fin.snoc_castSucc,
      Fin.init_def]
end FinSnocContract

section InvariantMeanHomotopy
variable {G : Type} [_root_.Group G] [TopologicalSpace G] [DiscreteTopology G]

private def snocSliceBCF (k : ℕ) (u : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1))
    (g : Fin k → G) : G →ᵇ ℝ :=
  mkDiscreteBCF (fun x ↦ u.1 (Fin.snoc (α := fun _ ↦ G) g x))
    (inhomogeneousCochainSupSeminorm u.1)
    fun x ↦ Real.norm_eq_abs (u.1 (Fin.snoc g x)) ▸
      norm_apply_le_inhomogeneousCochainSupSeminorm
        ((mem_boundedInhomogeneousCochainSubmodule_iff u.1).1 u.2) _

private lemma abs_homotopy_apply_le (m : TauCeti.Mean G) (k : ℕ)
    (u : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1)) (g : Fin k → G) :
    ‖(-1 : ℝ) ^ (k + 1) * bcfMean m (snocSliceBCF k u g)‖ ≤
      inhomogeneousCochainSupSeminorm u.1 := by
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  exact abs_bcfMean_le m _ fun x ↦ Real.norm_eq_abs (u.1 (Fin.snoc g x)) ▸
    norm_apply_le_inhomogeneousCochainSupSeminorm
      ((mem_boundedInhomogeneousCochainSubmodule_iff u.1).1 u.2) _

/-- Final-coordinate averaging $s_k \colon C_b^{k+1}(G; \mathbb{R}) \to_\mathbb{R} C_b^k(G;
\mathbb{R})$, $(s_k u)(g) := (-1)^{k+1} m(x \mapsto u(g, x))$. -/
def invariantMeanHomotopy (m : TauCeti.Mean G) (k : ℕ) :
    boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1) →ₗ[ℝ]
      boundedInhomogeneousCochainSubmodule ℝ G ℝ k where
  toFun u := ⟨fun g ↦ (-1 : ℝ) ^ (k + 1) * bcfMean m (snocSliceBCF k u g),
    (mem_boundedInhomogeneousCochainSubmodule_iff _).2 <|
      (isBoundedInhomogeneousCochain_iff _).2
        ⟨inhomogeneousCochainSupSeminorm u.1, inhomogeneousCochainSupSeminorm_nonneg u.1,
          abs_homotopy_apply_le m k u⟩⟩
  map_add' u₁ u₂ := Subtype.ext <| funext fun g ↦ by
    change (-1 : ℝ) ^ (k + 1) * bcfMean m _ = (-1 : ℝ) ^ (k + 1) * bcfMean m _ + _
    rw [← mul_add, ← map_add]; exact congrArg ((-1 : ℝ) ^ (k + 1) * ·)
      (congrArg (bcfMean m) (by ext x; rfl))
  map_smul' r u := Subtype.ext <| funext fun g ↦ by
    change (-1 : ℝ) ^ (k + 1) * bcfMean m _ = r * ((-1 : ℝ) ^ (k + 1) * bcfMean m _)
    rw [mul_left_comm, ← smul_eq_mul (a := r), ← map_smul]
    exact congrArg ((-1 : ℝ) ^ (k + 1) * ·) (congrArg (bcfMean m) (by ext x; rfl))

private lemma invariantMeanHomotopy_apply_val (m : TauCeti.Mean G) (k : ℕ)
    (u : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1)) (g : Fin k → G) :
    (invariantMeanHomotopy m k u).1 g =
      (-1 : ℝ) ^ (k + 1) * bcfMean m (snocSliceBCF k u g) := rfl

/-- Definitional evaluation formula for `PaperLib.groupCohomology.invariantMeanHomotopy` in terms
of `m`. -/
lemma invariantMeanHomotopy_def (m : TauCeti.Mean G) (k : ℕ)
    (u : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1)) {C : ℝ} (hu : ∀ w, |u.1 w| ≤ C)
    (g : Fin k → G) :
    (invariantMeanHomotopy m k u).1 g = (-1 : ℝ) ^ (k + 1) * m ((TauCeti.UCB.discreteAlgEquiv
      G).symm (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun x ↦ u.1 (Fin.snoc (α := fun _ ↦ G) g x)) C
        (fun x ↦ Real.norm_eq_abs (u.1 (Fin.snoc g x)) ▸ hu (Fin.snoc g x)))) := by
  rw [invariantMeanHomotopy_apply_val,
    show snocSliceBCF k u g = mkDiscreteBCF (fun x ↦ u.1 (Fin.snoc (α := fun _ ↦ G) g x)) C
      (fun x ↦ hu (Fin.snoc g x)) by ext x; rfl, bcfMean_eq]; rfl

/-- $s_k$ is $1$-Lipschitz in the supremum seminorm: $\|s_k(u)\|_\infty \le \|u\|_\infty$. -/
theorem inhomogeneousCochainSupSeminorm_invariantMeanHomotopy_le (m : TauCeti.Mean G) (k : ℕ)
    (u : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1)) :
    inhomogeneousCochainSupSeminorm (invariantMeanHomotopy m k u).1 ≤
      inhomogeneousCochainSupSeminorm u.1 :=
  inhomogeneousCochainSupSeminorm_le (abs_homotopy_apply_le m k u)

/-- **Contracting homotopy identity**: for a discrete group $G$ with left-invariant mean $m$,
$\delta^k(s_k u) + s_{k+1}(\delta^{k+1} u) = u$ for every $u \in C_b^{k+1}(G; \mathbb{R})$. -/
theorem d_invariantMeanHomotopy_add_invariantMeanHomotopy_d {m : TauCeti.Mean G}
    (hm : m.IsLeftInvariant) (k : ℕ) (u : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1))
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial ℝ G ℝ) :=
      Representation.isUniformlyBounded_trivial) :
    ((boundedInhomogeneousCochains (_root_.Representation.trivial ℝ G ℝ) hρ).d k (k + 1)
      (invariantMeanHomotopy m k u)).1 + (invariantMeanHomotopy m (k + 1)
        ((boundedInhomogeneousCochains (_root_.Representation.trivial ℝ G ℝ) hρ).d (k + 1) (k + 2)
          u)).1 = u.1 := by
  rw [boundedInhomogeneousCochains_d_val]; ext g; simp only [Pi.add_apply]
  have hsnoc_succ (x : G) : (fun i : Fin (k + 1) ↦ Fin.snoc (α := fun _ ↦ G) g x i.succ) =
      Fin.snoc (α := fun _ ↦ G) (fun i : Fin k ↦ g i.succ) x := by
    ext i; refine Fin.lastCases (by simp [Fin.succ_last]) (fun _ ↦ ?_) i
    rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
  have hsnoc_last (x : G) :
      Fin.contractNth (Fin.last (k + 1)) (· * ·) (Fin.snoc (α := fun _ ↦ G) g x) = g := by
    ext i; rw [Fin.contractNth_apply_of_lt _ _ _ _ i.is_lt, Fin.snoc_castSucc]
  have hbcf : snocSliceBCF (k + 1)
      ((boundedInhomogeneousCochains (_root_.Representation.trivial ℝ G ℝ) hρ).d (k + 1) (k + 2)
        u) g =
      snocSliceBCF k u (fun i ↦ g i.succ) + ∑ j : Fin k, ((-1 : ℝ) ^ ((j : ℕ) + 1)) •
        snocSliceBCF k u (Fin.contractNth j.castSucc (· * ·) g) + ((-1 : ℝ) ^ (k + 1)) •
        (snocSliceBCF k u (Fin.init g)).compContinuous (ContinuousMap.mulLeft (g (Fin.last k))) +
        ((-1 : ℝ) ^ (k + 2)) • BoundedContinuousFunction.const G (u.1 g) := by
    ext x; simp only [snocSliceBCF, mkDiscreteBCF_apply, add_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_apply, ContinuousMap.coe_mulLeft,
      BoundedContinuousFunction.compContinuous_apply, BoundedContinuousFunction.const_apply,
      smul_eq_mul]
    rw [boundedInhomogeneousCochains_d_val, inhomogeneousCochains.d_hom_apply,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have htriv₀ :
        (Rep.of (_root_.Representation.trivial ℝ G ℝ)).ρ (Fin.snoc (α := fun _ ↦ G) g x 0) =
          LinearMap.id := rfl
    rw [htriv₀, LinearMap.id_apply]
    simp only [smul_eq_mul, Fin.val_castSucc, Fin.val_last, hsnoc_succ,
      contractNth_snoc_castSucc_castSucc, contractNth_snoc_castSucc_last, hsnoc_last]; ring
  rw [inhomogeneousCochains.d_hom_apply, Fin.sum_univ_castSucc]
  simp only [invariantMeanHomotopy_apply_val]
  rw [hbcf, map_add, map_add, map_add, map_sum]
  simp only [map_smul, smul_eq_mul, bcfMean_leftMul hm, bcfMean_const, Fin.val_castSucc,
    Fin.val_last]
  have htriv : (Rep.of (_root_.Representation.trivial ℝ G ℝ)).ρ (g 0) = LinearMap.id := rfl
  have hinit : Fin.contractNth (Fin.last k) (· * ·) g = Fin.init g := by
    ext i; rw [Fin.contractNth_apply_of_lt _ _ _ _ i.is_lt, Fin.init_def]
  have hneg_pow : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [htriv, LinearMap.id_apply, hinit, show k + 2 = k + 1 + 1 from rfl,
    show (-1 : ℝ) ^ (k + 1 + 1) = -((-1 : ℝ) ^ (k + 1)) by rw [pow_succ]; ring]
  have hsum_eq : -((-1 : ℝ) ^ (k + 1)) * ∑ j : Fin k, (-1 : ℝ) ^ ((j : ℕ) + 1) *
        bcfMean m (snocSliceBCF k u (Fin.contractNth j.castSucc (· * ·) g)) =
      -(∑ i : Fin k, (-1 : ℝ) ^ ((i : ℕ) + 1) * ((-1 : ℝ) ^ (k + 1) *
        bcfMean m (snocSliceBCF k u (Fin.contractNth i.castSucc (· * ·) g)))) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linear_combination hsum_eq + hneg_pow * u.1 g

/-- **Norm-nonincreasing coboundary primitive**: on discrete amenable $G$, every $z \in Z_b^{k+1}(G;
\mathbb{R})$ is $\delta^k b$ for some $b \in C_b^k(G; \mathbb{R})$ with $\|b\|_\infty \le
\|z\|_\infty$. -/
theorem exists_coboundary_le_of_amenable [TauCeti.Amenable G] (k : ℕ)
    (z : boundedCocyclesSubmodule (_root_.Representation.trivial ℝ G ℝ) (k + 1)) :
    ∃ b : (Fin k → G) → ℝ, IsBoundedInhomogeneousCochain G ℝ k b ∧
      inhomogeneousCochains.d (Rep.of (_root_.Representation.trivial ℝ G ℝ)) k b = z.1 ∧
      inhomogeneousCochainSupSeminorm b ≤ inhomogeneousCochainSupSeminorm z.1 := by
  obtain ⟨m, hm⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G)
  let zu : boundedInhomogeneousCochainSubmodule ℝ G ℝ (k + 1) :=
    ⟨z.1, (mem_boundedInhomogeneousCochainSubmodule_iff _).2 (boundedCocyclesSubmodule_isBounded z)⟩
  have hhom := d_invariantMeanHomotopy_add_invariantMeanHomotopy_d hm k zu
  have hzd :
      (boundedInhomogeneousCochains _ Representation.isUniformlyBounded_trivial).d (k + 1)
        (k + 2) zu = 0 := Subtype.ext <| (boundedInhomogeneousCochains_d_val _ _ _ zu).trans
    (boundedCocyclesSubmodule_d_eq_zero z)
  rw [hzd, map_zero, ZeroMemClass.coe_zero, add_zero, boundedInhomogeneousCochains_d_val] at hhom
  exact ⟨(invariantMeanHomotopy m k zu).1,
    (mem_boundedInhomogeneousCochainSubmodule_iff _).1 (invariantMeanHomotopy m k zu).2, hhom,
    inhomogeneousCochainSupSeminorm_invariantMeanHomotopy_le m k zu⟩

/-- Degree-$n$ ($n \ge 1$) form of `PaperLib.groupCohomology.exists_coboundary_le_of_amenable`. -/
theorem exists_coboundary_sub_one_le_of_amenable [TauCeti.Amenable G] {n : ℕ} (hn : 1 ≤ n)
    (z : boundedCocyclesSubmodule (_root_.Representation.trivial ℝ G ℝ) n) :
    ∃ b : (Fin (n - 1) → G) → ℝ, IsBoundedInhomogeneousCochain G ℝ (n - 1) b ∧
      (∀ g : Fin n → G, inhomogeneousCochains.d (Rep.of (_root_.Representation.trivial ℝ G ℝ))
        (n - 1) b (g ∘ Fin.cast (Nat.sub_add_cancel hn)) = z.1 g) ∧
      inhomogeneousCochainSupSeminorm b ≤ inhomogeneousCochainSupSeminorm z.1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact let ⟨b, hb, hd, hle⟩ := exists_coboundary_le_of_amenable k z; ⟨b, hb, congrFun hd, hle⟩

/-- **Trauber–Johnson–Gromov amenable vanishing**: $H_b^n(G; \mathbb{R}) = 0$ for discrete amenable
$G$ and $n \ge 1$. -/
theorem isZero_boundedGroupCohomology_of_amenable [TauCeti.Amenable G] {n : ℕ} (hn : 1 ≤ n)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial ℝ G ℝ) :=
      Representation.isUniformlyBounded_trivial) :
    IsZero (boundedGroupCohomology (_root_.Representation.trivial ℝ G ℝ) hρ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [IsZero.iff_id_eq_zero]; ext α
  obtain ⟨z, rfl⟩ := boundedGroupCohomologyπ_surjective _ hρ (k + 1) α
  exact let ⟨b, hb, hd, _⟩ := exists_coboundary_le_of_amenable k z
    by simpa using (boundedGroupCohomologyπ_eq_zero_iff_succ _ hρ k z).2 ⟨b, hb, hd⟩

end InvariantMeanHomotopy

/-- Every finite group has vanishing real bounded group cohomology in all degrees $n \ge 1$. -/
theorem isZero_boundedGroupCohomology_of_finite (G : Type) [_root_.Group G] [Finite G] {n : ℕ}
    (hn : 1 ≤ n)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial ℝ G ℝ) :=
      Representation.isUniformlyBounded_trivial) :
    IsZero (boundedGroupCohomology (_root_.Representation.trivial ℝ G ℝ) hρ n) :=
  let _ : TopologicalSpace G := ⊥; have _ : DiscreteTopology G := ⟨rfl⟩
  isZero_boundedGroupCohomology_of_amenable hn hρ

/-- Every commutative group has vanishing real bounded group cohomology in all degrees $n \ge 1$. -/
theorem isZero_boundedGroupCohomology_of_commGroup (G : Type) [CommGroup G] {n : ℕ} (hn : 1 ≤ n)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial ℝ G ℝ) :=
      Representation.isUniformlyBounded_trivial) :
    IsZero (boundedGroupCohomology (_root_.Representation.trivial ℝ G ℝ) hρ n) :=
  let _ : TopologicalSpace G := ⊥; have _ : DiscreteTopology G := ⟨rfl⟩
  isZero_boundedGroupCohomology_of_amenable hn hρ

end groupCohomology

namespace Group
open _root_.Group
variable {G : Type} [_root_.Group G] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]

/-- On discrete amenable $G$, every homogeneous quasimorphism vanishes on $[G, G]$. -/
theorem IsHomogeneousQuasimorphism.apply_commutator_eq_zero_of_amenable {φ : G → ℝ}
    (hφ : IsHomogeneousQuasimorphism φ) {g : G} (hg : g ∈ commutator G) : φ g = 0 :=
  IsHomogeneousQuasimorphism.apply_commutator_eq_zero_of_isZero_boundedH2 hφ
    (groupCohomology.isZero_boundedGroupCohomology_of_amenable (by decide : 1 ≤ 2)) hg

end Group

/-! ### 3. Equivariant Orbit Trivializations and Quotient-Covering Pullback -/

namespace MulAction

/-- A map $\tau \colon E \to G$ out of a left $G$-set $E$ is a **$G$-equivariant orbit
trivialization** if $\tau(g \cdot e) = g \tau(e)$ for all $g \in G$ and $e \in E$. -/
def IsEquivariantOrbitTrivialization (G E : Type*) [_root_.Group G] [_root_.MulAction G E]
    (τ : E → G) : Prop :=
  ∀ (g : G) (e : E), τ (g • e) = g * τ e

/-- Unfolding equivalence for `PaperLib.MulAction.IsEquivariantOrbitTrivialization`. -/
@[grind =] lemma isEquivariantOrbitTrivialization_iff (G E : Type*) [_root_.Group G]
    [_root_.MulAction G E] (τ : E → G) :
    IsEquivariantOrbitTrivialization G E τ ↔ ∀ (g : G) (e : E), τ (g • e) = g * τ e :=
  Iff.rfl

/-- Ratios $(\tau(x))^{-1} \tau(y)$ of a $G$-equivariant orbit trivialization are $G$-invariant. -/
lemma IsEquivariantOrbitTrivialization.inv_mul_smul {G E : Type*} [_root_.Group G]
    [_root_.MulAction G E] {τ : E → G} (hτ : IsEquivariantOrbitTrivialization G E τ) (g : G)
    (x y : E) : (τ (g • x))⁻¹ * τ (g • y) = (τ x)⁻¹ * τ y := by
  rw [hτ g x, hτ g y, mul_inv_rev, mul_assoc, inv_mul_cancel_left]

section Witnesses

/-- Left action of `Multiplicative ℤ` on `ℝ` by integer addition $(g, x) \mapsto g + x$. -/
@[instance_reducible] def intAddRealMulAction : _root_.MulAction (Multiplicative ℤ) ℝ where
  smul g x := ((Multiplicative.toAdd g : ℤ) : ℝ) + x
  one_smul x := by change (((0 : ℤ) : ℝ) + x) = x; ring
  mul_smul g h x := by
    change (((Multiplicative.toAdd (g * h) : ℤ) : ℝ) + x) = _ + (_ + x)
    rw [toAdd_mul, Int.cast_add, add_assoc]

attribute [local instance] intAddRealMulAction

private lemma intAddRealMulAction_smul_def (g : Multiplicative ℤ) (x : ℝ) :
    g • x = ((Multiplicative.toAdd g : ℤ) : ℝ) + x := rfl

/-- Integer floor trivialization $\tau(x) = \lfloor x \rfloor$ on $\mathbb{R}$. -/
def intAddRealOrbitTrivialization (x : ℝ) : Multiplicative ℤ := Multiplicative.ofAdd ⌊x⌋

/-- Evaluation of `PaperLib.MulAction.intAddRealOrbitTrivialization` at $x \in \mathbb{R}$. -/
@[simp, grind =] lemma intAddRealOrbitTrivialization_apply (x : ℝ) :
    intAddRealOrbitTrivialization x = Multiplicative.ofAdd ⌊x⌋ := by rfl

/-- Positive witness: `intAddRealOrbitTrivialization` is `Multiplicative ℤ`-equivariant on `ℝ`. -/
theorem isEquivariantOrbitTrivialization_intFloor : @IsEquivariantOrbitTrivialization
    (Multiplicative ℤ) ℝ _ intAddRealMulAction intAddRealOrbitTrivialization :=
  fun g x ↦ by rw [intAddRealOrbitTrivialization_apply, intAddRealOrbitTrivialization_apply,
    intAddRealMulAction_smul_def, Int.floor_intCast_add, ofAdd_add, ofAdd_toAdd]

/-- Negative witness: constant $1$ on `ℝ` is not `Multiplicative ℤ`-equivariant. -/
theorem not_isEquivariantOrbitTrivialization_constOne_real : ¬ @IsEquivariantOrbitTrivialization
    (Multiplicative ℤ) ℝ _ intAddRealMulAction (fun _ ↦ 1) := fun h ↦ by
  have h1 := congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd 1) 0); simp at h1

end Witnesses
end MulAction

namespace SimplexCategory

/-- The $i$-th vertex of the topological $n$-simplex `SimplexCategory.toTop.obj ⦋n⦌`. -/
def toTopVertex (n : ℕ) (i : Fin (n + 1)) : _root_.SimplexCategory.toTop.{u}.obj ⦋n⦌ :=
  _root_.SimplexCategory.toTop.map (_root_.SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
    (_root_.SimplexCategory.toTopInitialVertex ⦋0⦌)

/-- Definitional characterization of `PaperLib.SimplexCategory.toTopVertex`. -/
lemma toTopVertex_def (n : ℕ) (i : Fin (n + 1)) :
    toTopVertex.{u} n i = _root_.SimplexCategory.toTop.map
      (_root_.SimplexCategory.const ⦋0⦌ ⦋n⦌ i)
      (_root_.SimplexCategory.toTopInitialVertex ⦋0⦌) := by rfl

/-- Action of a simplicial operator $\alpha \colon \lbrack m \rbrack \to \lbrack n \rbrack$ on
topological simplex vertices. -/
lemma toTop_map_toTopVertex {m n : ℕ} (α : ⦋m⦌ ⟶ ⦋n⦌) (i : Fin (m + 1)) :
    _root_.SimplexCategory.toTop.{u}.map α (toTopVertex m i) =
      toTopVertex n (α.toOrderHom i) :=
  ULift.ext <| by
    rw [toTopVertex, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      _root_.SimplexCategory.toTop_map_toTopInitialVertex_down, toTopVertex,
      _root_.SimplexCategory.toTop_map_toTopInitialVertex_down]; rfl

end SimplexCategory

namespace IsQuotientCoveringMap

section OrbitTrivialization
variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : E → B}
  {G : Type*} [_root_.Group G] [_root_.MulAction G E]
  (hp : _root_.IsQuotientCoveringMap p G)

/-- Canonical $G$-equivariant orbit trivialization $\tau \colon E \to G$ of a quotient $G$-cover. -/
def equivariantOrbitTrivialization (e : E) : G :=
  hp.fiberEquivGroup ⟨(hp.surjective (p e)).choose, (hp.surjective (p e)).choose_spec⟩ ⟨e, rfl⟩

/-- Definitional characterization of
`PaperLib.IsQuotientCoveringMap.equivariantOrbitTrivialization`. -/
lemma equivariantOrbitTrivialization_def (e : E) :
    equivariantOrbitTrivialization hp e = hp.fiberEquivGroup
      ⟨(hp.surjective (p e)).choose, (hp.surjective (p e)).choose_spec⟩ ⟨e, rfl⟩ := by rfl

include hp in
/-- `equivariantOrbitTrivialization` satisfies $\tau(g \cdot e) = g\tau(e)$. -/
theorem isEquivariantOrbitTrivialization :
    MulAction.IsEquivariantOrbitTrivialization G E (equivariantOrbitTrivialization hp) :=
  fun g e ↦ by
    let base : p ⁻¹' {p e} := ⟨_, (hp.surjective (p e)).choose_spec⟩
    let base' : p ⁻¹' {p (g • e)} := ⟨_, (hp.surjective (p (g • e))).choose_spec⟩
    have hbase : (base' : E) = (base : E) := by dsimp [base, base']; rw [hp.map_smul g]
    rw [equivariantOrbitTrivialization_def, hp.fiberEquivGroup_eq_iff, hbase, mul_smul,
      equivariantOrbitTrivialization_def, hp.fiberEquivGroup_smul_self]

include hp in
/-- Every quotient $G$-covering map admits a $G$-equivariant orbit trivialization. -/
theorem exists_equivariantOrbitTrivialization :
    ∃ τ : E → G, MulAction.IsEquivariantOrbitTrivialization G E τ :=
  ⟨equivariantOrbitTrivialization hp, isEquivariantOrbitTrivialization hp⟩

end OrbitTrivialization

section OrbitLift
variable {E : _root_.TopCat.{u}} {G k V : Type u} [_root_.Group G] [CommRing k]
  [AddCommGroup V] [Module k V]

/-- The $G$-invariant singular $n$-cochain $\widetilde{\Phi}_\tau^n(f)$ on $E$ evaluating $f \in G^n
\to V$ on consecutive $\tau$-ratios of the vertices of a singular $n$-simplex. -/
def orbitLiftCochain (τ : E → G) {n : ℕ} (f : (Fin n → G) → V) :
    (SSet.cochainComplex (_root_.TopCat.toSSet.obj E) k V).X n :=
  SSet.mkCochain (_root_.TopCat.toSSet.obj E) k fun lift ↦
    f fun i ↦ (τ (simplexMap lift (SimplexCategory.toTopVertex n i.castSucc)))⁻¹ *
      τ (simplexMap lift (SimplexCategory.toTopVertex n i.succ))

/-- Definitional characterization of `PaperLib.IsQuotientCoveringMap.orbitLiftCochain`. -/
lemma orbitLiftCochain_def (τ : E → G) {n : ℕ} (f : (Fin n → G) → V) :
    orbitLiftCochain (E := E) (k := k) τ f =
      SSet.mkCochain (_root_.TopCat.toSSet.obj E) k fun lift ↦ f fun i ↦
        (τ (simplexMap lift (SimplexCategory.toTopVertex n i.castSucc)))⁻¹ *
          τ (simplexMap lift (SimplexCategory.toTopVertex n i.succ)) := by rfl

/-- Evaluating `orbitLiftCochain τ f` on a singular $n$-simplex applies `f` to its consecutive
$\tau$-ratios. -/
@[simp, grind =] lemma cochainEval_orbitLiftCochain (τ : E → G) {n : ℕ} (f : (Fin n → G) → V)
    (lift : (_root_.TopCat.toSSet.obj E) _⦋n⦌) :
    SSet.cochainEval (_root_.TopCat.toSSet.obj E) lift
      (orbitLiftCochain (E := E) (k := k) τ f) = f fun i ↦
        (τ (simplexMap lift (SimplexCategory.toTopVertex n i.castSucc)))⁻¹ *
          τ (simplexMap lift (SimplexCategory.toTopVertex n i.succ)) :=
  SSet.cochainEval_mkCochain _ _ _

end OrbitLift

section OrbitPullback
variable {E B : _root_.TopCat.{u}} {p : E ⟶ B} {G k V : Type u} [_root_.Group G]
  [_root_.MulAction G E] (hp : _root_.IsQuotientCoveringMap p G)
  [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]

private abbrev chosenLift {n : ℕ} (σ : (_root_.TopCat.toSSet.obj B) _⦋n⦌) :
    (_root_.TopCat.toSSet.obj E) _⦋n⦌ :=
  (hp.toSSet_map_app_surjective (Opposite.op ⦋n⦌) σ).choose

private lemma chosenLift_spec {n : ℕ} (σ : (_root_.TopCat.toSSet.obj B) _⦋n⦌) :
    (_root_.TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) (chosenLift hp σ) = σ :=
  (hp.toSSet_map_app_surjective (Opposite.op ⦋n⦌) σ).choose_spec

private lemma chosenLift_smul_eq {m n : ℕ} (α : Opposite.op ⦋m⦌ ⟶ Opposite.op ⦋n⦌)
    (σ : (_root_.TopCat.toSSet.obj B) _⦋m⦌) :
    have := hp.toContinuousConstSMul
    ∃ g : G, chosenLift hp ((_root_.TopCat.toSSet.obj B).map α σ) =
      g • (_root_.TopCat.toSSet.obj E).map α (chosenLift hp σ) := by
  have := hp.toContinuousConstSMul
  obtain ⟨g, hg⟩ := (hp.toSSet_map_app_eq_iff
    (chosenLift hp ((_root_.TopCat.toSSet.obj B).map α σ))
    ((_root_.TopCat.toSSet.obj E).map α (chosenLift hp σ))).mp <| by
      rw [chosenLift_spec, ← congrArg ((_root_.TopCat.toSSet.obj B).map α) (chosenLift_spec hp σ)]
      exact (NatTrans.naturality_apply (_root_.TopCat.toSSet.map p) α (chosenLift hp σ)).symm
  exact ⟨g, hg.symm⟩

private def consecutiveRatios {m : ℕ} (v : Fin (m + 1) → G) (i : Fin m) : G :=
  (v i.castSucc)⁻¹ * v i.succ

private lemma consecutiveRatios_succ {m : ℕ} (v : Fin (m + 2) → G) (j : Fin (m + 1)) :
    consecutiveRatios (v ∘ j.succ.succAbove) =
      Fin.contractNth j (· * ·) (consecutiveRatios v) := by
  ext i; rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
  · rw [Fin.contractNth_apply_of_lt _ _ _ _ hlt]
    simp only [consecutiveRatios, Function.comp_apply, Fin.castSucc_succ,
      Fin.succAbove_of_castSucc_lt j.succ i.castSucc (by rw [← Fin.val_fin_lt]; simp; omega),
      Fin.succAbove_of_castSucc_lt j.succ i.succ (by rw [← Fin.val_fin_lt]; simp; omega)]
  · rw [Fin.contractNth_apply_of_eq _ _ _ _ heq]
    simp only [consecutiveRatios, Function.comp_apply, Fin.castSucc_succ, mul_assoc,
      mul_inv_cancel_left,
      Fin.succAbove_of_castSucc_lt j.succ i.castSucc (by rw [← Fin.val_fin_lt]; simp; omega),
      Fin.succAbove_of_le_castSucc j.succ i.succ (by rw [← Fin.val_fin_le]; simp; omega)]
  · rw [Fin.contractNth_apply_of_gt _ _ _ _ hgt]
    simp only [consecutiveRatios, Function.comp_apply, Fin.castSucc_succ,
      Fin.succAbove_of_le_castSucc j.succ i.castSucc (by rw [← Fin.val_fin_le]; simp; omega),
      Fin.succAbove_of_le_castSucc j.succ i.succ (by rw [← Fin.val_fin_le]; simp; omega)]

variable (G) in
private def homogeneousBarOrbit : _root_.SSet.{u} where
  obj n := _root_.MulAction.orbitRel.Quotient G (Fin (n.unop.len + 1) → G)
  map α := TypeCat.ofHom <| Quotient.map' (fun v ↦ v ∘ α.unop.toOrderHom) fun _ _ ⟨g, hg⟩ ↦
    ⟨g, by subst hg; rfl⟩
  map_id _ := by ext q; induction q using Quotient.inductionOn'; rfl
  map_comp _ _ := by ext q; induction q using Quotient.inductionOn'; rfl

private def orbitConsecutiveRatios {n : ℕ} (q : (homogeneousBarOrbit G) _⦋n⦌) : Fin n → G :=
  Quotient.liftOn' q consecutiveRatios fun _ v₂ ⟨g, hg⟩ ↦ by
    subst hg; ext i
    change (g * v₂ i.castSucc)⁻¹ * (g * v₂ i.succ) = (v₂ i.castSucc)⁻¹ * v₂ i.succ
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

private def barOrbitCochain {n : ℕ} (f : (Fin n → G) → V) :
    (SSet.cochainComplex (homogeneousBarOrbit G) k V).X n :=
  SSet.mkCochain (homogeneousBarOrbit G) k fun q ↦ f (orbitConsecutiveRatios q)

omit [IsBoundedSMul k V] in
private lemma isBoundedCochain_barOrbitCochain {n : ℕ} {f : (Fin n → G) → V}
    (hf : groupCohomology.IsBoundedInhomogeneousCochain G V n f) :
    SSet.IsBoundedCochain (homogeneousBarOrbit G) n (barOrbitCochain (k := k) f) := by
  obtain ⟨C, hC, hfC⟩ := (groupCohomology.isBoundedInhomogeneousCochain_iff f).1 hf
  exact (SSet.isBoundedCochain_iff (homogeneousBarOrbit G) n _).2 ⟨C, hC, fun q ↦ by
    rw [barOrbitCochain, SSet.cochainEval_mkCochain]; exact hfC _⟩

private def barOrbitBoundedCochains
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) :
    groupCohomology.boundedInhomogeneousCochains (_root_.Representation.trivial k G V) hρ ⟶
      SSet.boundedCochainComplex (homogeneousBarOrbit G) k V where
  f n := ModuleCat.ofHom (X := (groupCohomology.boundedInhomogeneousCochains _ hρ).X n)
    (Y := (SSet.boundedCochainComplex (homogeneousBarOrbit G) k V).X n)
    { toFun f := ⟨barOrbitCochain (k := k) f.1,
        (SSet.mem_boundedCochainSubmodule (homogeneousBarOrbit G) k V).2 <|
          isBoundedCochain_barOrbitCochain
            ((groupCohomology.mem_boundedInhomogeneousCochainSubmodule_iff f.1).1 f.2)⟩
      map_add' f₁ f₂ := Subtype.ext <| SSet.cochain_ext fun q ↦ by
        change _ = SSet.cochainEval (homogeneousBarOrbit G) q
          (barOrbitCochain (k := k) f₁.1 + barOrbitCochain (k := k) f₂.1)
        simp only [barOrbitCochain, SSet.cochainEval_add, SSet.cochainEval_mkCochain]; rfl
      map_smul' r f := Subtype.ext <| SSet.cochain_ext fun q ↦ by
        change _ = SSet.cochainEval (homogeneousBarOrbit G) q
          (r • barOrbitCochain (k := k) f.1)
        simp only [barOrbitCochain, SSet.cochainEval_smul, SSet.cochainEval_mkCochain]; rfl }
  comm' i j (hij : i + 1 = j) := by
    subst hij; refine ModuleCat.hom_ext <| LinearMap.ext fun f ↦ Subtype.ext ?_
    let φ : (SSet.boundedCochainComplex (homogeneousBarOrbit G) k V).X i :=
      ⟨barOrbitCochain (k := k) f.1,
        (SSet.mem_boundedCochainSubmodule (homogeneousBarOrbit G) k V).2 <|
          isBoundedCochain_barOrbitCochain
            ((groupCohomology.mem_boundedInhomogeneousCochainSubmodule_iff f.1).1 f.2)⟩
    change ((SSet.boundedCochainComplex (homogeneousBarOrbit G) k V).d i (i + 1) φ).1 =
      barOrbitCochain (k := k)
        (((groupCohomology.boundedInhomogeneousCochains _ hρ).d i _ f).1)
    rw [SSet.boundedCochainComplex_d_val (homogeneousBarOrbit G) k V i (i + 1) φ,
      groupCohomology.boundedInhomogeneousCochains_d_val]
    refine SSet.cochain_ext fun q ↦ ?_
    rw [SSet.cochainEval_d, barOrbitCochain, SSet.cochainEval_mkCochain, Fin.sum_univ_succ,
      _root_.inhomogeneousCochains.d_hom_apply]
    obtain ⟨v, rfl⟩ : ∃ v : Fin (i + 2) → G,
        (Quotient.mk'' v : (homogeneousBarOrbit G) _⦋i + 1⦌) = q :=
      ⟨Quotient.out q, Quotient.out_eq q⟩
    have htriv :
        (Rep.of (_root_.Representation.trivial k G V)).ρ (consecutiveRatios v 0) =
          LinearMap.id := rfl
    simp only [φ, barOrbitCochain, SSet.cochainEval_mkCochain, Fin.val_zero, pow_zero, one_zsmul,
      Fin.val_succ]
    change (f.1 (consecutiveRatios (v ∘ (0 : Fin (i + 2)).succAbove)) + ∑ j : Fin (i + 1),
      (-1 : ℤ) ^ ((j : ℕ) + 1) • f.1 (consecutiveRatios (v ∘ j.succ.succAbove))) =
      (Rep.of (_root_.Representation.trivial k G V)).ρ (consecutiveRatios v 0)
        (f.1 fun m ↦ consecutiveRatios v m.succ) + ∑ j : Fin (i + 1), (-1 : k) ^ ((j : ℕ) + 1) •
          f.1 (Fin.contractNth j (· * ·) (consecutiveRatios v))
    rw [htriv, LinearMap.id_apply, show consecutiveRatios (v ∘ (0 : Fin (i + 2)).succAbove) =
      fun m ↦ consecutiveRatios v m.succ by
        ext m; simp [consecutiveRatios, Fin.succAbove_zero, Fin.castSucc_succ]]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [consecutiveRatios_succ, ← Int.cast_smul_eq_zsmul k, Int.cast_pow, Int.cast_neg,
      Int.cast_one]

private lemma groupCohomologyLift_ker_le {X : _root_.SSet.{u}}
    {hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)}
    (Φ : groupCohomology.boundedInhomogeneousCochains (_root_.Representation.trivial k G V) hρ ⟶
      SSet.boundedCochainComplex X k V) (n : ℕ) :
    LinearMap.ker
      (groupCohomology.boundedGroupCohomologyπ (_root_.Representation.trivial k G V) hρ n) ≤
    LinearMap.ker ((HomologicalComplex.homologyMap Φ n).hom.comp
      ((groupCohomology.boundedInhomogeneousCochains _ hρ).moduleCatHomologyClass (m := n + 1)
        (CochainComplex.next ℕ n)
        (groupCohomology.cocyclesToBoundedCochainsLinearMap
          (_root_.Representation.trivial k G V) hρ n)
        (groupCohomology.cocyclesToBoundedCochains_d
          (_root_.Representation.trivial k G V) hρ n))) := by
  intro z hz; rw [LinearMap.mem_ker] at hz ⊢; cases n with
  | zero =>
    rw [groupCohomology.boundedGroupCohomologyπ_zero_injective _ hρ (hz.trans (map_zero _).symm),
      map_zero]
  | succ m =>
    obtain ⟨b, hb_bdd, hb_eq⟩ :=
      (groupCohomology.boundedGroupCohomologyπ_eq_zero_iff_succ _ hρ m z).1 hz
    suffices h0 : (groupCohomology.boundedInhomogeneousCochains _ hρ).moduleCatHomologyClass
        (m := m + 2) (CochainComplex.next ℕ (m + 1))
        (groupCohomology.cocyclesToBoundedCochainsLinearMap
          (_root_.Representation.trivial k G V) hρ (m + 1))
        (groupCohomology.cocyclesToBoundedCochains_d
          (_root_.Representation.trivial k G V) hρ (m + 1)) z = 0 by
      rw [LinearMap.comp_apply, h0, map_zero]
    rw [(groupCohomology.boundedInhomogeneousCochains _ hρ).moduleCatHomologyClass_eq_zero_iff
      _ _ _ (CochainComplex.prev_nat_succ m)]
    let bb : (groupCohomology.boundedInhomogeneousCochains _ hρ).X m :=
      ⟨b, (groupCohomology.mem_boundedInhomogeneousCochainSubmodule_iff b).2 hb_bdd⟩
    exact ⟨bb, Subtype.ext <|
      ((groupCohomology.boundedInhomogeneousCochains_d_val _ hρ m bb).trans hb_eq).trans
        (groupCohomology.cocyclesToBoundedCochainsLinearMap_apply_val _ hρ (m + 1) z).symm⟩

private def groupCohomologyLift {X : _root_.SSet.{u}}
    {hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)}
    (Φ : groupCohomology.boundedInhomogeneousCochains (_root_.Representation.trivial k G V) hρ ⟶
      SSet.boundedCochainComplex X k V) (n : ℕ) :
    groupCohomology.boundedGroupCohomology (_root_.Representation.trivial k G V) hρ n ⟶
      SSet.boundedCohomology X k V n :=
  let π := groupCohomology.boundedGroupCohomologyπ (_root_.Representation.trivial k G V) hρ n
  ModuleCat.ofHom <|
    (Submodule.liftQ (LinearMap.ker π) _ (groupCohomologyLift_ker_le Φ n)).comp
      (π.quotKerEquivOfSurjective
        (groupCohomology.boundedGroupCohomologyπ_surjective _ hρ n)).symm.toLinearMap

private lemma groupCohomologyLift_π {X : _root_.SSet.{u}}
    {hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)}
    (Φ : groupCohomology.boundedInhomogeneousCochains (_root_.Representation.trivial k G V) hρ ⟶
      SSet.boundedCochainComplex X k V) (n : ℕ)
    (z : groupCohomology.boundedCocyclesSubmodule (_root_.Representation.trivial k G V) n) :
    groupCohomologyLift Φ n
      (groupCohomology.boundedGroupCohomologyπ (_root_.Representation.trivial k G V) hρ n z) =
    HomologicalComplex.homologyMap Φ n
      (((groupCohomology.boundedInhomogeneousCochains _ hρ).homologyπ n).hom
        ((groupCohomology.boundedInhomogeneousCochains _ hρ).moduleCatCyclesMk
          (groupCohomology.cocyclesToBoundedCochainsLinearMap
            (_root_.Representation.trivial k G V) hρ n z)
          _ (CochainComplex.next ℕ n)
          (groupCohomology.cocyclesToBoundedCochains_d
            (_root_.Representation.trivial k G V) hρ n z))) := by
  let π := groupCohomology.boundedGroupCohomologyπ (_root_.Representation.trivial k G V) hρ n
  let e := π.quotKerEquivOfSurjective (groupCohomology.boundedGroupCohomologyπ_surjective _ hρ n)
  have he : e.symm (π z) = Submodule.Quotient.mk z := e.symm_apply_eq.mpr rfl
  change Submodule.liftQ _ _ (groupCohomologyLift_ker_le Φ n) (e.symm (π z)) = _
  rw [he, Submodule.liftQ_apply, LinearMap.comp_apply,
    (groupCohomology.boundedInhomogeneousCochains _ hρ).moduleCatHomologyClass_apply]

private def orbitClassifyingMap (τ : E → G)
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ) :
    _root_.TopCat.toSSet.obj B ⟶ homogeneousBarOrbit G where
  app n := TypeCat.ofHom fun σ ↦ Quotient.mk'' fun i : Fin (n.unop.len + 1) ↦
    τ (simplexMap (hp.toSSet_map_app_surjective n σ).choose
      (SimplexCategory.toTopVertex n.unop.len i))
  naturality := fun ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ α ↦ by
    have := hp.toContinuousConstSMul; ext σ; dsimp [homogeneousBarOrbit]
    obtain ⟨g, hg⟩ := chosenLift_smul_eq hp α σ; refine Quotient.sound' ⟨g, funext fun i ↦ ?_⟩
    change g * τ (simplexMap (chosenLift hp σ)
        (SimplexCategory.toTopVertex m (α.unop.toOrderHom i))) =
      τ (simplexMap (chosenLift hp ((_root_.TopCat.toSSet.obj B).map α σ))
        (SimplexCategory.toTopVertex n i))
    rw [hg, toSSetObj_smul_def, simplexMap_app]
    change _ = τ (g • simplexMap _ (SimplexCategory.toTopVertex n i))
    rw [hτ, simplexMap_map, ContinuousMap.comp_apply, SimplexCategory.toTop_map_toTopVertex]

/-- The $1$-Lipschitz cochain map $\Phi_\tau^\bullet \colon C_b^\bullet(G; V) \to C_b^\bullet(B; V)$
induced by a $G$-equivariant orbit trivialization $\tau \colon E \to G$. -/
def orbitPullbackCochains {τ : E → G} (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) :
    groupCohomology.boundedInhomogeneousCochains (_root_.Representation.trivial k G V) hρ ⟶
      TopCat.boundedSingularCochainComplex B k V :=
  barOrbitBoundedCochains hρ ≫ SSet.boundedCochainMap (orbitClassifyingMap hp τ hτ)

private lemma orbitPullbackCochains_eq {τ : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)) :
    orbitPullbackCochains hp hτ hρ =
      barOrbitBoundedCochains hρ ≫ SSet.boundedCochainMap (orbitClassifyingMap hp τ hτ) := rfl

/-- The descended bounded singular $n$-cochain $\Phi_\tau^n(f) \in C_b^n(B; V)$ on $B$. -/
def orbitPullbackCochain {τ : E → G} (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    {n : ℕ} (f : (groupCohomology.boundedInhomogeneousCochains
      (_root_.Representation.trivial k G V) Representation.isUniformlyBounded_trivial).X n) :
    (TopCat.boundedSingularCochainComplex B k V).X n :=
  (orbitPullbackCochains hp hτ Representation.isUniformlyBounded_trivial).f n f

/-- Definitional characterization of `PaperLib.IsQuotientCoveringMap.orbitPullbackCochain`. -/
lemma orbitPullbackCochain_def {τ : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ) {n : ℕ}
    (f : (groupCohomology.boundedInhomogeneousCochains
      (_root_.Representation.trivial k G V) Representation.isUniformlyBounded_trivial).X n) :
    orbitPullbackCochain hp hτ f =
      (orbitPullbackCochains hp hτ Representation.isUniformlyBounded_trivial).f n f := by rfl

/-- Evaluating $\Phi_\tau^n(f)$ on $\sigma$ equals $\widetilde{\Phi}_\tau^n(f)$ on any lift. -/
theorem cochainEval_orbitPullbackCochains_of_lift {τ : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)) {n : ℕ}
    (f : (groupCohomology.boundedInhomogeneousCochains
      (_root_.Representation.trivial k G V) hρ).X n)
    (σ : (_root_.TopCat.toSSet.obj B) _⦋n⦌) (lift : (_root_.TopCat.toSSet.obj E) _⦋n⦌)
    (hlift : (_root_.TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) lift = σ) :
    SSet.cochainEval (_root_.TopCat.toSSet.obj B) σ
        (((orbitPullbackCochains hp hτ hρ).f n f).1) =
      SSet.cochainEval (_root_.TopCat.toSSet.obj E) lift
        (orbitLiftCochain (E := E) (k := k) τ f.1) := by
  have := hp.toContinuousConstSMul
  obtain ⟨g, hg⟩ := (hp.toSSet_map_app_eq_iff (chosenLift hp σ) lift).mp
    ((chosenLift_spec hp σ).trans hlift.symm)
  have hsmul (x : _root_.SimplexCategory.toTop.{u}.obj ⦋n⦌) :
      simplexMap (chosenLift hp σ) x = g • simplexMap lift x := by
    rw [← hg, toSSetObj_smul_def, simplexMap_app]; rfl
  rw [orbitPullbackCochains_eq hp hτ hρ, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    SSet.boundedCochainMap_f_val, SSet.cochainEval_cochainComplexMap]
  change SSet.cochainEval (homogeneousBarOrbit G) ((orbitClassifyingMap hp τ hτ).app _ σ)
    (barOrbitCochain (k := k) f.1) = _
  rw [barOrbitCochain, SSet.cochainEval_mkCochain, cochainEval_orbitLiftCochain]
  refine congrArg f.1 (funext fun i ↦ ?_)
  change (τ (simplexMap (chosenLift hp σ) _))⁻¹ * τ (simplexMap (chosenLift hp σ) _) = _
  rw [hsmul, hsmul, hτ.inv_mul_smul]

/-- Explicit cochain formula for the degree-$n$ component of
`PaperLib.IsQuotientCoveringMap.orbitPullbackCochains`. -/
lemma orbitPullbackCochains_f_def {τ : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)) {n : ℕ}
    (f : (groupCohomology.boundedInhomogeneousCochains
      (_root_.Representation.trivial k G V) hρ).X n) :
    ((orbitPullbackCochains hp hτ hρ).f n f).1 =
      SSet.mkCochain (_root_.TopCat.toSSet.obj B) k fun σ ↦
        SSet.cochainEval (_root_.TopCat.toSSet.obj E)
          ((hp.toSSet_map_app_surjective (Opposite.op ⦋n⦌) σ).choose)
          (orbitLiftCochain (E := E) (k := k) τ f.1) :=
  SSet.cochain_ext fun σ ↦ by
    rw [SSet.cochainEval_mkCochain]
    exact cochainEval_orbitPullbackCochains_of_lift hp hτ hρ f σ _ (chosenLift_spec hp σ)

/-- $\Phi_\tau^n$ is $1$-Lipschitz: $\|\Phi_\tau^n(f)\|_\infty \le \|f\|_\infty$. -/
theorem cochainSupSeminorm_orbitPullbackCochain_le {τ : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) {n : ℕ}
    (f : (groupCohomology.boundedInhomogeneousCochains
      (_root_.Representation.trivial k G V) hρ).X n) :
    SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj B) n
        (((orbitPullbackCochains hp hτ hρ).f n f).1) ≤
      groupCohomology.inhomogeneousCochainSupSeminorm f.1 := by
  have hf_bdd := (groupCohomology.mem_boundedInhomogeneousCochainSubmodule_iff f.1).1 f.2
  refine (SSet.cochainSupSeminorm_le_iff (_root_.TopCat.toSSet.obj B)
    ((SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj B) k V).1
      ((orbitPullbackCochains hp hτ hρ).f n f).2)
    (groupCohomology.inhomogeneousCochainSupSeminorm_nonneg f.1)).2 fun σ ↦ ?_
  rw [cochainEval_orbitPullbackCochains_of_lift hp hτ hρ f σ (chosenLift hp σ)
    (chosenLift_spec hp σ), cochainEval_orbitLiftCochain]
  exact groupCohomology.norm_apply_le_inhomogeneousCochainSupSeminorm hf_bdd _

open MonoidalCategory CartesianMonoidalCategory in
private def orbitClassifyingSSetHomotopy {τ τ' : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hτ' : MulAction.IsEquivariantOrbitTrivialization G E τ') :
    _root_.SSet.Homotopy (orbitClassifyingMap hp τ hτ) (orbitClassifyingMap hp τ' hτ') where
  h :=
    { app n := TypeCat.ofHom fun q ↦
        let lift := (hp.toSSet_map_app_surjective n q.1).choose
        Quotient.mk'' fun j : Fin (n.unop.len + 1) ↦
          if (_root_.SSet.stdSimplex.objEquiv q.2).toOrderHom j = 0 then
            τ (simplexMap lift (SimplexCategory.toTopVertex n.unop.len j))
          else τ' (simplexMap lift (SimplexCategory.toTopVertex n.unop.len j))
      naturality := fun ⟨⟨m⟩⟩ ⟨⟨n⟩⟩ α ↦ by
        have := hp.toContinuousConstSMul; ext q; dsimp [homogeneousBarOrbit]
        obtain ⟨g, hg⟩ := chosenLift_smul_eq hp α q.1; refine Quotient.sound' ⟨g, funext fun j ↦ ?_⟩
        have hsmul :
            simplexMap (chosenLift hp ((_root_.TopCat.toSSet.obj B).map α q.1))
                (SimplexCategory.toTopVertex n j) =
              g • simplexMap ((_root_.TopCat.toSSet.obj E).map α (chosenLift hp q.1))
                (SimplexCategory.toTopVertex n j) := by
          rw [hg, toSSetObj_smul_def, simplexMap_app]; rfl
        change g * (if (_root_.SSet.stdSimplex.objEquiv q.2).toOrderHom (α.unop.toOrderHom j) = 0
            then τ (simplexMap (chosenLift hp q.1)
              (SimplexCategory.toTopVertex m (α.unop.toOrderHom j)))
            else τ' (simplexMap (chosenLift hp q.1)
              (SimplexCategory.toTopVertex m (α.unop.toOrderHom j)))) =
          if (_root_.SSet.stdSimplex.objEquiv q.2).toOrderHom (α.unop.toOrderHom j) = 0 then
            τ (simplexMap (chosenLift hp ((_root_.TopCat.toSSet.obj B).map α q.1))
              (SimplexCategory.toTopVertex n j))
          else τ' (simplexMap (chosenLift hp ((_root_.TopCat.toSSet.obj B).map α q.1))
            (SimplexCategory.toTopVertex n j))
        split_ifs <;> rw [hsmul, simplexMap_map, ContinuousMap.comp_apply,
          SimplexCategory.toTop_map_toTopVertex]
        · exact (hτ _ _).symm
        · exact (hτ' _ _).symm }
  h₀ := by
    ext ⟨⟨n⟩⟩ σ; dsimp [orbitClassifyingMap]; apply congrArg Quotient.mk''; ext j
    change (if (_root_.SSet.stdSimplex.objEquiv
        ((_root_.SSet.ι₀.app (Opposite.op ⦋n⦌) σ).2)).toOrderHom j = 0
      then τ (simplexMap (chosenLift hp (_root_.SSet.ι₀.app (Opposite.op ⦋n⦌) σ).1) _)
      else τ' (simplexMap (chosenLift hp (_root_.SSet.ι₀.app (Opposite.op ⦋n⦌) σ).1) _)) = _
    simp
  h₁ := by
    ext ⟨⟨n⟩⟩ σ; dsimp [orbitClassifyingMap]; apply congrArg Quotient.mk''; ext j
    change (if (_root_.SSet.stdSimplex.objEquiv
        ((_root_.SSet.ι₁.app (Opposite.op ⦋n⦌) σ).2)).toOrderHom j = 0
      then τ (simplexMap (chosenLift hp (_root_.SSet.ι₁.app (Opposite.op ⦋n⦌) σ).1) _)
      else τ' (simplexMap (chosenLift hp (_root_.SSet.ι₁.app (Opposite.op ⦋n⦌) σ).1) _)) = _
    simp
  rel := by ext _ ⟨⟨_, hx⟩, _⟩; exact hx.elim

/-- **Independence of orbit trivialization**: any two $G$-equivariant orbit trivializations $\tau,
\tau' \colon E \to G$ induce identical homomorphisms $H_b^n(G; V) \to H_b^n(B; V)$. -/
theorem orbitPullbackCohomology_eq {τ τ' : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hτ' : MulAction.IsEquivariantOrbitTrivialization G E τ')
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) (n : ℕ) :
    HomologicalComplex.homologyMap (orbitPullbackCochains hp (k := k) (V := V) hτ hρ) n =
      HomologicalComplex.homologyMap (orbitPullbackCochains hp (k := k) (V := V) hτ' hρ) n := by
  rw [orbitPullbackCochains_eq hp hτ hρ, orbitPullbackCochains_eq hp hτ' hρ,
    HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
  exact congrArg (_ ≫ ·) <|
    PaperLib.CategoryTheory.SimplicialObject.Homotopy.congr_boundedCohomologyMap
      (orbitClassifyingSSetHomotopy hp hτ hτ').toSimplicialObjectHomotopy k V n

variable (k V) in
/-- Canonical $1$-Lipschitz $k$-linear homomorphism $\Theta_p^n \colon H_b^n(G; V) \to H_b^n(B; V)$
of a quotient $G$-covering map $p \colon E \to B$, independent of orbit trivialization. -/
def orbitPullbackCohomology
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) (n : ℕ) :
    groupCohomology.boundedGroupCohomology (_root_.Representation.trivial k G V) hρ n ⟶
      TopCat.boundedSingularCohomology B k V n :=
  groupCohomologyLift
    (orbitPullbackCochains hp (k := k) (V := V) (isEquivariantOrbitTrivialization hp) hρ) n

private lemma orbitPullbackCohomology_eq_lift
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)) (n : ℕ) :
    orbitPullbackCohomology k V hp hρ n = groupCohomologyLift
      (orbitPullbackCochains hp (k := k) (V := V) (isEquivariantOrbitTrivialization hp) hρ) n :=
  rfl

/-- Evaluating $\Theta_p^n$ on $[z]_b$ agrees with the cohomology class of $\Phi_\tau^n(z)$ for any
$G$-equivariant orbit trivialization $\tau \colon E \to G$. -/
theorem exists_cycle_orbitPullbackCohomology_π {τ : E → G}
    (hτ : MulAction.IsEquivariantOrbitTrivialization G E τ)
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) (n : ℕ)
    (z : groupCohomology.boundedCocyclesSubmodule (_root_.Representation.trivial k G V) n) :
    ∃ zc : (TopCat.boundedSingularCochainComplex B k V).cycles n,
      (TopCat.boundedSingularCochainComplex B k V).iCycles n zc =
        (orbitPullbackCochains hp hτ hρ).f n
          ⟨z.1, (groupCohomology.mem_boundedInhomogeneousCochainSubmodule_iff z.1).2
            (groupCohomology.boundedCocyclesSubmodule_isBounded z)⟩ ∧
      (TopCat.boundedSingularCochainComplex B k V).homologyπ n zc =
        orbitPullbackCohomology k V hp hρ n
          (groupCohomology.boundedGroupCohomologyπ (_root_.Representation.trivial k G V) hρ n z) :=
  by
  let zg := (groupCohomology.boundedInhomogeneousCochains _ hρ).moduleCatCyclesMk
    (groupCohomology.cocyclesToBoundedCochainsLinearMap
      (_root_.Representation.trivial k G V) hρ n z)
    _ (CochainComplex.next ℕ n)
    (groupCohomology.cocyclesToBoundedCochains_d (_root_.Representation.trivial k G V) hρ n z)
  refine ⟨HomologicalComplex.cyclesMap (orbitPullbackCochains hp hτ hρ) n zg, ?_, ?_⟩
  · rw [HomologicalComplex.moduleCat_iCycles_cyclesMap_apply,
      HomologicalComplex.iCycles_moduleCatCyclesMk]
    exact congrArg ((orbitPullbackCochains hp hτ hρ).f n) <| Subtype.ext <|
      groupCohomology.cocyclesToBoundedCochainsLinearMap_apply_val _ hρ n z
  · rw [orbitPullbackCohomology_eq_lift hp hρ n, groupCohomologyLift_π,
      orbitPullbackCohomology_eq hp (isEquivariantOrbitTrivialization hp) hτ hρ n]
    exact (HomologicalComplex.moduleCat_homologyMap_homologyπ
      (orbitPullbackCochains hp hτ hρ) n zg).symm

/-- $\Theta_p^n \colon H_b^n(G; V) \to H_b^n(B; V)$ is $1$-Lipschitz for Gromov's seminorms. -/
theorem boundedSingularCohomologySeminorm_orbitPullbackCohomology_le
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) (n : ℕ)
    (α : groupCohomology.boundedGroupCohomology (_root_.Representation.trivial k G V) hρ n) :
    TopCat.boundedSingularCohomologySeminorm B (orbitPullbackCohomology k V hp hρ n α) ≤
      groupCohomology.boundedGroupCohomologySeminorm α := by
  refine groupCohomology.le_boundedGroupCohomologySeminorm_iff.2 fun z hz ↦ ?_; subst hz
  obtain ⟨zc, hi, hπ⟩ :=
    exists_cycle_orbitPullbackCohomology_π hp (isEquivariantOrbitTrivialization hp) hρ n z
  exact (SSet.boundedCohomologySeminorm_le_cochainSupSeminorm (_root_.TopCat.toSSet.obj B) zc
    hπ).trans (hi ▸ cochainSupSeminorm_orbitPullbackCochain_le hp
      (isEquivariantOrbitTrivialization hp) hρ _)

end OrbitPullback
end IsQuotientCoveringMap

namespace BoundedCohomology

/-- Canonical $1$-Lipschitz $k$-linear homomorphism $H_b^n(G; V) \to H_b^n(BG; V)$ into the bounded
singular cohomology of Milnor's classifying space `TauCeti.classifyingSpace G`. -/
def classifyingSpaceOrbitPullbackCohomology (G k V : Type u) [_root_.Group G]
    [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V) :=
      Representation.isUniformlyBounded_trivial) (n : ℕ) :
    groupCohomology.boundedGroupCohomology (_root_.Representation.trivial k G V) hρ n ⟶
      TopCat.boundedSingularCohomology (_root_.TopCat.of (TauCeti.classifyingSpace G)) k V n :=
  IsQuotientCoveringMap.orbitPullbackCohomology k V
    (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G)
    (p := _root_.TopCat.ofHom
      ⟨TauCeti.classifyingSpaceProj G, TauCeti.continuous_classifyingSpaceProj G⟩) hρ n

/-- Definitional characterization of
`PaperLib.BoundedCohomology.classifyingSpaceOrbitPullbackCohomology`. -/
lemma classifyingSpaceOrbitPullbackCohomology_def (G k V : Type u) [_root_.Group G]
    [SeminormedCommRing k] [SeminormedAddCommGroup V] [Module k V] [IsBoundedSMul k V]
    (hρ : Representation.IsUniformlyBounded (_root_.Representation.trivial k G V)) (n : ℕ) :
    classifyingSpaceOrbitPullbackCohomology G k V hρ n =
      IsQuotientCoveringMap.orbitPullbackCohomology k V
        (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G)
        (p := _root_.TopCat.ofHom
          ⟨TauCeti.classifyingSpaceProj G,
            TauCeti.continuous_classifyingSpaceProj G⟩) hρ n := by
  rfl

end BoundedCohomology

/-! ### 4. Amenable Covering Transfer, Aspherical Vanishing, and Simplicial Volume -/

namespace IsQuotientCoveringMap
section DeckTransferReal
variable {E B : _root_.TopCat.{0}} {p : E ⟶ B} {G : Type} [_root_.Group G]
  [_root_.MulAction G E] (hp : _root_.IsQuotientCoveringMap p G)
  [TopologicalSpace G] [DiscreteTopology G]

omit [TopologicalSpace G] [DiscreteTopology G] in
private lemma smul_δ_eq {n : ℕ} (g : G) (lift : (_root_.TopCat.toSSet.obj E) _⦋n + 1⦌)
    (i : Fin (n + 2)) :
    have := hp.toContinuousConstSMul
    (_root_.TopCat.toSSet.obj E).δ i (g • lift) = g • (_root_.TopCat.toSSet.obj E).δ i lift := by
  have := hp.toContinuousConstSMul
  exact (_root_.SSet.δ_naturality_apply
    (_root_.TopCat.toSSet.map (_root_.TopCat.ofHom ⟨(g • · : E → E), continuous_const_smul g⟩))
    i lift).symm

private def deckSliceBCF {n : ℕ} (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n)
    (lift : (_root_.TopCat.toSSet.obj E) _⦋n⦌) : G →ᵇ ℝ :=
  have := hp.toContinuousConstSMul
  mkDiscreteBCF (fun g : G ↦ SSet.cochainEval (_root_.TopCat.toSSet.obj E) (g⁻¹ • lift) ψ.1)
    (SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj E) n ψ.1) fun g ↦
      Real.norm_eq_abs _ ▸ SSet.norm_cochainEval_le_cochainSupSeminorm (_root_.TopCat.toSSet.obj E)
        ((SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj E) ℝ ℝ).1 ψ.2) (g⁻¹ • lift)

private lemma abs_bcfMean_deckSliceBCF_le (m : TauCeti.Mean G) {n : ℕ}
    (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n)
    (lift : (_root_.TopCat.toSSet.obj E) _⦋n⦌) :
    ‖bcfMean m (deckSliceBCF hp ψ lift)‖ ≤
      SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj E) n ψ.1 := by
  have := hp.toContinuousConstSMul; rw [Real.norm_eq_abs]
  exact abs_bcfMean_le m _ fun g ↦ Real.norm_eq_abs _ ▸
    SSet.norm_cochainEval_le_cochainSupSeminorm (_root_.TopCat.toSSet.obj E)
      ((SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj E) ℝ ℝ).1 ψ.2) (g⁻¹ • lift)

/-- Deck-averaged bounded singular $n$-cochain $\mathrm{tr}_p^n(\psi) \in C_b^n(B; \mathbb{R})$
associated to a discrete mean $m$ on $G$. -/
def deckTransferCochain (m : TauCeti.Mean G) {n : ℕ}
    (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n) :
    (TopCat.boundedSingularCochainComplex B ℝ ℝ).X n :=
  ⟨SSet.mkCochain (_root_.TopCat.toSSet.obj B) ℝ
      fun σ ↦ bcfMean m (deckSliceBCF hp ψ (chosenLift hp σ)),
    (SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj B) ℝ ℝ).2 <|
      (SSet.isBoundedCochain_iff (_root_.TopCat.toSSet.obj B) n _).2
        ⟨SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj E) n ψ.1,
          SSet.cochainSupSeminorm_nonneg (_root_.TopCat.toSSet.obj E) n ψ.1, fun σ ↦ by
            rw [SSet.cochainEval_mkCochain]; exact abs_bcfMean_deckSliceBCF_le hp m ψ _⟩⟩

private lemma deckTransferCochain_val (m : TauCeti.Mean G) {n : ℕ}
    (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n) :
    (deckTransferCochain hp m ψ).1 = SSet.mkCochain (_root_.TopCat.toSSet.obj B) ℝ
      fun σ ↦ bcfMean m (deckSliceBCF hp ψ (chosenLift hp σ)) := rfl

/-- Definitional characterization of `PaperLib.IsQuotientCoveringMap.deckTransferCochain`
via `m`. -/
lemma deckTransferCochain_def (m : TauCeti.Mean G) {n : ℕ}
    (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n) :
    have := hp.toContinuousConstSMul
    (deckTransferCochain hp m ψ).1 = SSet.mkCochain (_root_.TopCat.toSSet.obj B) ℝ fun σ ↦
      let lift := (hp.toSSet_map_app_surjective (Opposite.op ⦋n⦌) σ).choose
      m ((TauCeti.UCB.discreteAlgEquiv G).symm
        (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun g : G ↦ SSet.cochainEval (_root_.TopCat.toSSet.obj E) (g⁻¹ • lift) ψ.1)
        (SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj E) n ψ.1) fun g ↦
          SSet.norm_cochainEval_le_cochainSupSeminorm (_root_.TopCat.toSSet.obj E)
            ((SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj E) ℝ ℝ).1 ψ.2)
            (g⁻¹ • lift))) := by
  have := hp.toContinuousConstSMul; rw [deckTransferCochain_val]
  refine SSet.cochain_ext fun σ ↦ ?_
  rw [SSet.cochainEval_mkCochain, SSet.cochainEval_mkCochain, bcfMean_eq]
  exact congrArg (fun f ↦ m ((TauCeti.UCB.discreteAlgEquiv G).symm f)) (by ext g; rfl)

private lemma cochainEval_deckTransferCochain_eq_bcfMean {m : TauCeti.Mean G}
    (hm : m.IsLeftInvariant) {n : ℕ} (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n)
    (σ : (_root_.TopCat.toSSet.obj B) _⦋n⦌) (lift : (_root_.TopCat.toSSet.obj E) _⦋n⦌)
    (hlift : (_root_.TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) lift = σ) :
    SSet.cochainEval (_root_.TopCat.toSSet.obj B) σ (deckTransferCochain hp m ψ).1 =
      bcfMean m (deckSliceBCF hp ψ lift) := by
  have := hp.toContinuousConstSMul
  rw [deckTransferCochain_val, SSet.cochainEval_mkCochain]
  obtain ⟨h, hh⟩ := (hp.toSSet_map_app_eq_iff (chosenLift hp σ) lift).mp
    ((chosenLift_spec hp σ).trans hlift.symm)
  have hslice : deckSliceBCF hp ψ (chosenLift hp σ) =
      (deckSliceBCF hp ψ lift).compContinuous (ContinuousMap.mulLeft h⁻¹) := by
    ext g; simp only [deckSliceBCF, mkDiscreteBCF_apply,
      BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mulLeft]
    rw [← hh, mul_inv_rev, inv_inv, mul_smul]
  rw [hslice, bcfMean_leftMul hm]

/-- Lift-independence of `PaperLib.IsQuotientCoveringMap.deckTransferCochain` for a
left-invariant mean. -/
theorem cochainEval_deckTransferCochain_of_lift {m : TauCeti.Mean G} (hm : m.IsLeftInvariant)
    {n : ℕ} (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n)
    (σ : (_root_.TopCat.toSSet.obj B) _⦋n⦌) (lift : (_root_.TopCat.toSSet.obj E) _⦋n⦌)
    (hlift : (_root_.TopCat.toSSet.map p).app (Opposite.op ⦋n⦌) lift = σ) :
    have := hp.toContinuousConstSMul
    SSet.cochainEval (_root_.TopCat.toSSet.obj B) σ (deckTransferCochain hp m ψ).1 =
      m ((TauCeti.UCB.discreteAlgEquiv G).symm
        (BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun g : G ↦ SSet.cochainEval (_root_.TopCat.toSSet.obj E) (g⁻¹ • lift) ψ.1)
        (SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj E) n ψ.1) fun g ↦
          SSet.norm_cochainEval_le_cochainSupSeminorm (_root_.TopCat.toSSet.obj E)
            ((SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj E) ℝ ℝ).1 ψ.2)
            (g⁻¹ • lift))) := by
  have := hp.toContinuousConstSMul
  rw [cochainEval_deckTransferCochain_eq_bcfMean hp hm ψ σ lift hlift, bcfMean_eq]
  exact congrArg (fun f ↦ m ((TauCeti.UCB.discreteAlgEquiv G).symm f)) (by ext g; rfl)

/-- Deck averaging is $1$-Lipschitz: $\|\mathrm{tr}_p^n(\psi)\|_\infty \le \|\psi\|_\infty$. -/
theorem cochainSupSeminorm_deckTransferCochain_le (m : TauCeti.Mean G) {n : ℕ}
    (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n) :
    SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj B) n (deckTransferCochain hp m ψ).1 ≤
      SSet.cochainSupSeminorm (_root_.TopCat.toSSet.obj E) n ψ.1 :=
  (SSet.cochainSupSeminorm_le_iff (_root_.TopCat.toSSet.obj B)
    ((SSet.mem_boundedCochainSubmodule (_root_.TopCat.toSSet.obj B) ℝ ℝ).1
      (deckTransferCochain hp m ψ).2)
    (SSet.cochainSupSeminorm_nonneg (_root_.TopCat.toSSet.obj E) n ψ.1)).2 fun σ ↦ by
      rw [deckTransferCochain_val, SSet.cochainEval_mkCochain]
      exact abs_bcfMean_deckSliceBCF_le hp m ψ _

/-- Gromov's $1$-Lipschitz deck-averaging cochain map $\mathrm{tr}_p^\bullet \colon C_b^\bullet(E;
\mathbb{R}) \to C_b^\bullet(B; \mathbb{R})$. -/
def deckTransferCochains {m : TauCeti.Mean G} (hm : m.IsLeftInvariant) :
    TopCat.boundedSingularCochainComplex E ℝ ℝ ⟶
      TopCat.boundedSingularCochainComplex B ℝ ℝ where
  f n := ModuleCat.ofHom (X := (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n)
    (Y := (TopCat.boundedSingularCochainComplex B ℝ ℝ).X n)
    { toFun := deckTransferCochain hp m
      map_add' ψ₁ ψ₂ := Subtype.ext <| SSet.cochain_ext fun σ ↦ by
        change _ = SSet.cochainEval (_root_.TopCat.toSSet.obj B) σ (_ + _)
        rw [SSet.cochainEval_add,
          cochainEval_deckTransferCochain_eq_bcfMean hp hm _ σ _ (chosenLift_spec hp σ),
          cochainEval_deckTransferCochain_eq_bcfMean hp hm ψ₁ σ _ (chosenLift_spec hp σ),
          cochainEval_deckTransferCochain_eq_bcfMean hp hm ψ₂ σ _ (chosenLift_spec hp σ),
          ← map_add]
        exact congrArg (bcfMean m) (by
          ext g
          simp only [deckSliceBCF, mkDiscreteBCF_apply, add_apply]
          rw [show (ψ₁ + ψ₂).1 = ψ₁.1 + ψ₂.1 from rfl, SSet.cochainEval_add])
      map_smul' r ψ := Subtype.ext <| SSet.cochain_ext fun σ ↦ by
        change _ = SSet.cochainEval (_root_.TopCat.toSSet.obj B) σ (r • _)
        rw [SSet.cochainEval_smul, smul_eq_mul,
          cochainEval_deckTransferCochain_eq_bcfMean hp hm _ σ _ (chosenLift_spec hp σ),
          cochainEval_deckTransferCochain_eq_bcfMean hp hm ψ σ _ (chosenLift_spec hp σ),
          ← smul_eq_mul, ← map_smul]
        exact congrArg (bcfMean m) (by
          have := hp.toContinuousConstSMul
          ext g
          simp only [deckSliceBCF, mkDiscreteBCF_apply, smul_apply, smul_eq_mul]
          change SSet.cochainEval (_root_.TopCat.toSSet.obj E) (g⁻¹ • chosenLift hp σ) (r • ψ.1) =
            _
          rw [SSet.cochainEval_smul, smul_eq_mul]) }
  comm' i j (hij : i + 1 = j) := by
    subst hij; have := hp.toContinuousConstSMul
    refine ModuleCat.hom_ext <| LinearMap.ext fun ψ ↦ Subtype.ext ?_
    change ((TopCat.boundedSingularCochainComplex B ℝ ℝ).d i (i + 1)
        (deckTransferCochain hp m ψ)).1 =
      (deckTransferCochain hp m
        ((TopCat.boundedSingularCochainComplex E ℝ ℝ).d i (i + 1) ψ)).1
    rw [SSet.boundedCochainComplex_d_val (_root_.TopCat.toSSet.obj B) ℝ ℝ i (i + 1) _]
    refine SSet.cochain_ext fun σ ↦ ?_; set lift := chosenLift hp σ
    rw [SSet.cochainEval_d,
      cochainEval_deckTransferCochain_eq_bcfMean hp hm _ σ lift (chosenLift_spec hp σ)]
    have hslice_d :
        deckSliceBCF hp ((TopCat.boundedSingularCochainComplex E ℝ ℝ).d i (i + 1) ψ) lift =
          ∑ r : Fin (i + 2), ((-1 : ℝ) ^ (r : ℕ)) •
            deckSliceBCF hp ψ ((_root_.TopCat.toSSet.obj E).δ r lift) := by
      ext g; simp only [deckSliceBCF, mkDiscreteBCF_apply, FunLike.coe_sum, Finset.sum_apply,
        smul_apply, smul_eq_mul,
        SSet.boundedCochainComplex_d_val (_root_.TopCat.toSSet.obj E) ℝ ℝ i (i + 1) ψ,
        SSet.cochainEval_d]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [smul_δ_eq hp g⁻¹ lift r, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [hslice_d, map_sum]; refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hδ := (_root_.SSet.δ_naturality_apply (_root_.TopCat.toSSet.map p) r lift).trans
      (congrArg ((_root_.TopCat.toSSet.obj B).δ r) (chosenLift_spec hp σ))
    rw [cochainEval_deckTransferCochain_eq_bcfMean hp hm ψ _ _ hδ, map_smul, smul_eq_mul,
      zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]

/-- Applying `deckTransferCochains hm` in degree $n$ evaluates `deckTransferCochain m`. -/
@[simp, grind =] lemma deckTransferCochains_f_apply {m : TauCeti.Mean G} (hm : m.IsLeftInvariant)
    (n : ℕ) (ψ : (TopCat.boundedSingularCochainComplex E ℝ ℝ).X n) :
    (deckTransferCochains hp hm).f n ψ = deckTransferCochain hp m ψ := by rfl

/-- **Splitting at the cochain level**: $\mathrm{tr}_p^\bullet \circ p^* = \mathrm{id}$. -/
@[reassoc (attr := simp)] theorem boundedSingularCochainMap_comp_deckTransferCochains
    {m : TauCeti.Mean G} (hm : m.IsLeftInvariant) :
    TopCat.boundedSingularCochainMap p ≫ deckTransferCochains hp hm =
      𝟙 (TopCat.boundedSingularCochainComplex B ℝ ℝ) := by
  have := hp.toContinuousConstSMul; ext n φ; apply Subtype.ext; refine SSet.cochain_ext fun σ ↦ ?_
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, deckTransferCochains_f_apply,
    cochainEval_deckTransferCochain_eq_bcfMean hp hm _ σ (chosenLift hp σ) (chosenLift_spec hp σ)]
  have hconst : deckSliceBCF hp ((TopCat.boundedSingularCochainMap (k := ℝ) (V := ℝ) p).f n φ)
      (chosenLift hp σ) = BoundedContinuousFunction.const G
        (SSet.cochainEval (_root_.TopCat.toSSet.obj B) σ φ.1) := by
    ext g; simp only [deckSliceBCF, mkDiscreteBCF_apply, BoundedContinuousFunction.const_apply]
    rw [SSet.boundedCochainMap_f_val, SSet.cochainEval_cochainComplexMap,
      (hp.toSSet_map_app_eq_iff (g⁻¹ • chosenLift hp σ) (chosenLift hp σ)).mpr ⟨g⁻¹, rfl⟩,
      chosenLift_spec hp σ]
  rw [hconst, bcfMean_const]; rfl

/-- Induced $1$-Lipschitz $\mathbb{R}$-linear cohomology transfer $\mathrm{tr}_p^n \colon H_b^n(E;
\mathbb{R}) \to H_b^n(B; \mathbb{R})$. -/
def deckTransferCohomology {m : TauCeti.Mean G} (hm : m.IsLeftInvariant) (n : ℕ) :
    TopCat.boundedSingularCohomology E ℝ ℝ n ⟶ TopCat.boundedSingularCohomology B ℝ ℝ n :=
  HomologicalComplex.homologyMap (deckTransferCochains hp hm) n

/-- Definitional characterization of `PaperLib.IsQuotientCoveringMap.deckTransferCohomology`. -/
lemma deckTransferCohomology_def {m : TauCeti.Mean G} (hm : m.IsLeftInvariant) (n : ℕ) :
    deckTransferCohomology hp hm n =
      HomologicalComplex.homologyMap (deckTransferCochains hp hm) n := by rfl

/-- $\mathrm{tr}_p^n$ is $1$-Lipschitz for Gromov's $\ell^\infty$-seminorm. -/
theorem boundedSingularCohomologySeminorm_deckTransferCohomology_le {m : TauCeti.Mean G}
    (hm : m.IsLeftInvariant) (n : ℕ) (α : TopCat.boundedSingularCohomology E ℝ ℝ n) :
    TopCat.boundedSingularCohomologySeminorm B (deckTransferCohomology hp hm n α) ≤
      TopCat.boundedSingularCohomologySeminorm E α := by
  simpa [deckTransferCohomology_def] using
    SSet.boundedCohomologySeminorm_homologyMap_le_mul (deckTransferCochains hp hm) zero_le_one
      (fun ψ ↦ by simpa using cochainSupSeminorm_deckTransferCochain_le hp m ψ) α

/-- **Left-inverse splitting on bounded cohomology**: $\mathrm{tr}_p^n \circ p^* = \mathrm{id}$. -/
@[reassoc (attr := simp)] theorem boundedSingularCohomologyMap_comp_deckTransfer
    {m : TauCeti.Mean G} (hm : m.IsLeftInvariant) (n : ℕ) :
    TopCat.boundedSingularCohomologyMap p n ≫ deckTransferCohomology hp hm n =
      𝟙 (TopCat.boundedSingularCohomology B ℝ ℝ n) := by
  change HomologicalComplex.homologyMap (TopCat.boundedSingularCochainMap p) n ≫ _ = _
  rw [deckTransferCohomology_def, ← HomologicalComplex.homologyMap_comp,
    boundedSingularCochainMap_comp_deckTransferCochains, HomologicalComplex.homologyMap_id]

include hp in
/-- **Gromov's amenable covering injection**: $p^*$ is injective on $H_b^n(B; \mathbb{R})$ for every
quotient $G$-cover with discrete amenable deck group $G$. -/
theorem injective_boundedSingularCohomologyMap_of_amenable [TauCeti.Amenable G] (n : ℕ) :
    Function.Injective (TopCat.boundedSingularCohomologyMap (k := ℝ) (V := ℝ) p n) := by
  obtain ⟨m, hm⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G)
  refine Function.LeftInverse.injective (g := deckTransferCohomology hp hm n) fun α ↦ ?_
  have h := ConcreteCategory.congr_hom (boundedSingularCohomologyMap_comp_deckTransfer hp hm n) α
  rwa [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at h

include hp in
/-- Categorical monomorphism form of
`PaperLib.IsQuotientCoveringMap.injective_boundedSingularCohomologyMap_of_amenable`. -/
theorem mono_boundedSingularCohomologyMap_of_amenable [TauCeti.Amenable G] (n : ℕ) :
    Mono (TopCat.boundedSingularCohomologyMap (k := ℝ) (V := ℝ) p n) :=
  (ModuleCat.mono_iff_injective _).2 (injective_boundedSingularCohomologyMap_of_amenable hp n)

include hp in
/-- **Gromov's amenable covering isometry**: $\|p^* \alpha\|_\infty = \|\alpha\|_\infty$ for every
quotient $G$-cover with discrete amenable deck group $G$. -/
theorem boundedSingularCohomologySeminorm_map_of_amenable [TauCeti.Amenable G] (n : ℕ)
    (α : TopCat.boundedSingularCohomology B ℝ ℝ n) :
    TopCat.boundedSingularCohomologySeminorm E (TopCat.boundedSingularCohomologyMap p n α) =
      TopCat.boundedSingularCohomologySeminorm B α := by
  obtain ⟨m, hm⟩ := TauCeti.Amenable.exists_isLeftInvariant (G := G)
  have hret := ConcreteCategory.congr_hom (boundedSingularCohomologyMap_comp_deckTransfer hp hm n) α
  rw [ConcreteCategory.comp_apply, ConcreteCategory.id_apply] at hret
  exact le_antisymm (TopCat.boundedSingularCohomologySeminorm_map_le p n α) <|
    (congrArg (TopCat.boundedSingularCohomologySeminorm B) hret.symm).trans_le
      (boundedSingularCohomologySeminorm_deckTransferCohomology_le hp hm n _)

include hp in
/-- **Aspherical amenable vanishing**: $H_b^n(B; \mathbb{R}) = 0$ ($n \ge 1$) for any quotient
$G$-cover with contractible total space $E$ and discrete amenable deck group $G$. -/
theorem isZero_boundedSingularCohomology_of_contractible_of_amenable [ContractibleSpace E]
    [TauCeti.Amenable G] {n : ℕ} (hn : 1 ≤ n) :
    IsZero (TopCat.boundedSingularCohomology B ℝ ℝ n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; rw [IsZero.iff_id_eq_zero]; ext α
  apply injective_boundedSingularCohomologyMap_of_amenable hp (k + 1)
  simpa using ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1
    (TopCat.isZero_boundedSingularCohomology_of_contractibleSpace E ℝ ℝ k)) _

end DeckTransferReal
end IsQuotientCoveringMap

namespace BoundedCohomology

/-- Milnor's classifying space `TauCeti.classifyingSpace G` of any discrete amenable group $G$ has
$H_b^n(BG; \mathbb{R}) = 0$ for all $n \ge 1$. -/
theorem isZero_boundedSingularCohomology_classifyingSpace_of_amenable (G : Type) [_root_.Group G]
    [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G] {n : ℕ} (hn : 1 ≤ n) :
    IsZero (TopCat.boundedSingularCohomology (_root_.TopCat.of (TauCeti.classifyingSpace G)) ℝ ℝ
      n) :=
  IsQuotientCoveringMap.isZero_boundedSingularCohomology_of_contractible_of_amenable
    (TauCeti.isQuotientCoveringMap_classifyingSpaceProj G)
    (p := _root_.TopCat.ofHom
      ⟨TauCeti.classifyingSpaceProj G, TauCeti.continuous_classifyingSpaceProj G⟩) hn

end BoundedCohomology

namespace HomologicalOrientation

/-- **Vanishing simplicial volume of amenable-covered aspherical manifolds**: if a compact oriented
topological $n$-manifold $(M, o)$ without boundary ($n \ge 1$) admits a quotient $G$-cover with
contractible total space and discrete amenable deck group $G$, then $\|M\| = 0$. -/
theorem simplicialVolume_eq_zero_of_amenable_contractible_cover {M E_cov G E_model : Type}
    [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E_model] [NormedSpace ℝ E_model]
    [FiniteDimensional ℝ E_model] [ChartedSpace E_model M] [CompactSpace M]
    [TopologicalSpace E_cov] [ContractibleSpace E_cov] [_root_.Group G]
    [_root_.MulAction G E_cov] [TopologicalSpace G] [DiscreteTopology G] [TauCeti.Amenable G]
    {n : ℕ} (o : TauCeti.HomologicalOrientation M E_model n) (hn : finrank ℝ E_model = n)
    (hn_pos : 1 ≤ n) {p : E_cov → M} (hp : _root_.IsQuotientCoveringMap p G) :
    o.simplicialVolume hn = 0 := by
  have h0 := IsQuotientCoveringMap.isZero_boundedSingularCohomology_of_contractible_of_amenable hp
    (E := _root_.TopCat.of E_cov) (B := _root_.TopCat.of M)
    (p := _root_.TopCat.ofHom ⟨p, hp.continuous⟩) hn_pos
  refine (simplicialVolume_eq_zero_iff_forall_singularKronecker_eq_zero o hn).2 fun α ↦ ?_
  rw [show α = 0 from ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).1 h0) α, map_zero,
    map_zero]; rfl

end HomologicalOrientation

end PaperLib
