module

public import PaperLib.Dynamics.FixedPoints.RegularEquivariant

/-!
# Basic Maps, Representation Equivariant Degrees, and Odd-Multiplicity Product Expansion

This module formalizes the antipodal basic map $b_V = -\mathrm{Id}_V$ (`Dynamics.basicMap`), the
orbit-type fixed-point dimension $\dim_k V^{(L)}$ (`Dynamics.orbitTypeFixedFinrank`), the axiomatic
and canonical basic degrees $\deg_V \in A(G)$ (`Dynamics.IsBasicDegreeElement`,
`Dynamics.canonicalBasicDegree`) of finite-dimensional real $G$-representations in the Burnside ring
$A(G)$ of a finite group $G$, their identification with `Dynamics.regularEquivariantDegree` of
$-\mathrm{Id}_V$ on $B_1(0)$, maximal-orbit-type coefficient constraints, involutivity
($(\deg_V)^2 = 1_{A(G)}$), the odd-multiplicity product expansion across negative eigenvalues, and
explicit evaluations on trivial and $\mathbb{Z}^\times$ reflection representations.

## Main declarations

- `Dynamics.basicMap`, `Dynamics.orbitTypesIn`, `Dynamics.orbitTypeFixedFinrank`: the antipodal map
  $-\mathrm{Id}_V$, orbit types occurring in $V \setminus \{0\}$, and well-defined orbit-type
  fixed-subspace dimensions $\dim_k V^{(L)}$ on finite-dimensional $k$-representations.
- `Dynamics.IsBasicDegreeElement`, `Dynamics.IsBasicDegreeElement.unique`,
  `Dynamics.IsBasicDegreeElement.coeff_recurrence`,
  `Dynamics.IsBasicDegreeElement.coeff_eq_of_maximal`, `Dynamics.IsBasicDegreeElement.sq_eq_one`,
  `Dynamics.basicDegree_prod_pow_eq_prod_filter_odd`,
  `Dynamics.basicDegree_product_expansion_odd_filter`: basic degree elements in $A(G)$, maximal
  orbit-type coefficient constraints, involutivity, and odd-multiplicity product reduction.
- `Dynamics.canonicalBasicDegree`, `Dynamics.regularEquivariantDegree_basicMap_ball`,
  `Dynamics.canonicalBasicDegree_coeff_recurrence`, `Dynamics.canonicalBasicDegree_sq_eq_one`,
  `Dynamics.canonicalBasicDegree_units_int_real`: canonical basic degree reconstructed via
  `BurnsideRing.ofMarks`, identification with
  $G\text{-}\deg_{\mathrm{reg}}(-\mathrm{Id}_V, B_1(0))$, and explicit $\mathbb{Z}^\times$
  reflection evaluation $(\mathbb{Z}^\times) - (\{1\})$.
-/

@[expose] public section

open scoped Pointwise

namespace MulAction

/-- The inverse of a $G$-equivariant $k$-linear isomorphism $e : V \simeq_k W$ is $G$-equivariant.
-/
theorem IsEquivariant.symm_linearEquiv {k G V W : Type*} [Semiring k] [SMul G V] [SMul G W]
    [AddCommMonoid V] [AddCommMonoid W] [Module k V] [Module k W] {e : V ≃ₗ[k] W}
    (he : IsEquivariant G e) : IsEquivariant G e.symm :=
  he.symm (e := e.toEquiv)

end MulAction

namespace Dynamics

section FixedFinrankAndBasicMap

/-- The basic map $b_V := -\mathrm{Id}_V$ on a type $V$ with negation. -/
def basicMap (V : Type*) [Neg V] (x : V) : V := -x

/-- Definitional equality for `Dynamics.basicMap`. -/
theorem basicMap_def (V : Type*) [Neg V] : basicMap V = fun x ↦ -x := rfl

/-- Evaluation formula for `Dynamics.basicMap`: `basicMap V x = -x`. -/
@[simp, grind =]
theorem basicMap_apply {V : Type*} [Neg V] (x : V) : basicMap V x = -x := rfl

/-- The basic map $-\mathrm{Id}_V$ on an additive commutative group $V$ is an involution. -/
theorem basicMap_involutive (V : Type*) [AddCommGroup V] : Function.Involutive (basicMap V) :=
  neg_involutive

/-- The basic map $-\mathrm{Id}_V$ on an additive commutative group $V$ is bijective. -/
theorem basicMap_bijective (V : Type*) [AddCommGroup V] : Function.Bijective (basicMap V) :=
  (basicMap_involutive V).bijective

/-- The basic map $-\mathrm{Id}_V$ on a distributive $G$-representation $V$ is $G$-equivariant. -/
theorem basicMap_isEquivariant {G : Type*} [Group G] (V : Type*) [AddCommGroup V]
    [DistribMulAction G V] : MulAction.IsEquivariant G (basicMap V) :=
  (MulAction.IsEquivariant.id G V).neg

/-- $k$-linear isomorphism $V^{H_1} \simeq_k V^{H_2}$ induced by scalar action of $g \in G$ when
$g H_1 g^{-1} = H_2$. -/
def fixedSubmoduleConjLinearEquiv (k : Type*) {G V : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]
    {H₁ H₂ : Subgroup G} (g : G) (hconj : MulAut.conj g • H₁ = H₂) :
    fixedSubmodule k H₁ V ≃ₗ[k] fixedSubmodule k H₂ V where
  toFun u := ⟨g • u.1, smul_mem_fixedPointsSet_of_conj hconj u.2⟩
  invFun w := ⟨g⁻¹ • w.1, smul_mem_fixedPointsSet_of_conj
    (by rw [← hconj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]) w.2⟩
  left_inv u := Subtype.ext (inv_smul_smul g u.1)
  right_inv w := Subtype.ext (smul_inv_smul g w.1)
  map_add' u₁ u₂ := Subtype.ext (smul_add g u₁.1 u₂.1)
  map_smul' r u := Subtype.ext (smul_comm g r u.1)

/-- Definitional equality for `Dynamics.fixedSubmoduleConjLinearEquiv`. -/
theorem fixedSubmoduleConjLinearEquiv_def (k : Type*) {G V : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]
    {H₁ H₂ : Subgroup G} (g : G) (hconj : MulAut.conj g • H₁ = H₂) :
    fixedSubmoduleConjLinearEquiv (V := V) k g hconj =
      { toFun := fun u ↦ ⟨g • u.1, smul_mem_fixedPointsSet_of_conj hconj u.2⟩
        invFun := fun w ↦ ⟨g⁻¹ • w.1, smul_mem_fixedPointsSet_of_conj
          (by rw [← hconj, ← mul_smul, ← map_mul, inv_mul_cancel, map_one, one_smul]) w.2⟩
        left_inv := fun u ↦ Subtype.ext (inv_smul_smul g u.1)
        right_inv := fun w ↦ Subtype.ext (smul_inv_smul g w.1)
        map_add' := fun u₁ u₂ ↦ Subtype.ext (smul_add g u₁.1 u₂.1)
        map_smul' := fun r u ↦ Subtype.ext (smul_comm g r u.1) } := rfl

/-- Conjugate subgroups $H_1, H_2 \le G$ have equal $k$-linear `Module.finrank` on their fixed-point
submodules $V^{H_1}$ and $V^{H_2}$. -/
theorem finrank_fixedSubmodule_eq_of_isConjugate (k V : Type*) {G : Type*} [Semiring k] [Group G]
    [AddCommMonoid V] [Module k V] [DistribMulAction G V] [SMulCommClass G k V]
    {H₁ H₂ : Subgroup G} (hconj : Subgroup.IsConjugate H₁ H₂) :
    Module.finrank k (fixedSubmodule k H₁ V) = Module.finrank k (fixedSubmodule k H₂ V) := by
  rcases Subgroup.isConjugate_iff.mp hconj with ⟨g, hg⟩
  exact (fixedSubmoduleConjLinearEquiv k g hg).finrank_eq

/-- The set $\Phi(G; V) \subseteq \Phi(G)$ of orbit types occurring at nonzero vectors
$u \in V \setminus \{0\}$. -/
def orbitTypesIn (G V : Type*) [Group G] [Zero V] [MulAction G V] : Set (OrbitType G) :=
  {o : OrbitType G | ∃ u : V, u ≠ 0 ∧ OrbitType.mk (MulAction.stabilizer G u) = o}

/-- Definitional equality for `Dynamics.orbitTypesIn`. -/
theorem orbitTypesIn_def (G V : Type*) [Group G] [Zero V] [MulAction G V] :
    orbitTypesIn G V =
      {o : OrbitType G | ∃ u : V, u ≠ 0 ∧ OrbitType.mk (MulAction.stabilizer G u) = o} := rfl

/-- Membership characterization for `Dynamics.orbitTypesIn`. -/
@[simp, grind =]
theorem mem_orbitTypesIn_iff {G V : Type*} [Group G] [Zero V] [MulAction G V] {o : OrbitType G} :
    o ∈ orbitTypesIn G V ↔ ∃ u : V, u ≠ 0 ∧ OrbitType.mk (MulAction.stabilizer G u) = o := Iff.rfl

private lemma card_range_finBasis_eq_finrank (k W : Type*) [DivisionRing k] [AddCommGroup W]
    [Module k W] [FiniteDimensional k W] :
    Nat.card (Set.range (Module.finBasis k W)) = Module.finrank k W := by
  rw [Nat.card_range_of_injective (Module.finBasis k W).injective, Nat.card_fin]

/-- The well-defined orbit-type fixed-subspace dimension $\dim_k V^{(L)} \in \mathbb{N}$ of a
finite-dimensional $k$-linear $G$-representation $V$ over a division ring $k$ at $o_L \in \Phi(G)$,
defined as the basis cardinality of $V^L$. -/
noncomputable def orbitTypeFixedFinrank {G : Type*} [Group G] (k V : Type*) [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [DistribMulAction G V]
    [SMulCommClass G k V] (oL : OrbitType G) : ℕ :=
  Quotient.lift (s := Subgroup.conjSetoid G)
    (fun L : Subgroup G ↦ Nat.card (Set.range (Module.finBasis k (fixedSubmodule k L V))))
    (fun L₁ L₂ h ↦ by
      rw [card_range_finBasis_eq_finrank, card_range_finBasis_eq_finrank]
      exact finrank_fixedSubmodule_eq_of_isConjugate k V h) oL

/-- Definitional equality for `Dynamics.orbitTypeFixedFinrank`. -/
theorem orbitTypeFixedFinrank_def {G : Type*} [Group G] (k V : Type*) [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [DistribMulAction G V]
    [SMulCommClass G k V] (oL : OrbitType G) :
    orbitTypeFixedFinrank k V oL =
      Quotient.lift (s := Subgroup.conjSetoid G)
        (fun L : Subgroup G ↦ Nat.card (Set.range (Module.finBasis k (fixedSubmodule k L V))))
        (fun L₁ L₂ h ↦ by
          rw [card_range_finBasis_eq_finrank, card_range_finBasis_eq_finrank]
          exact finrank_fixedSubmodule_eq_of_isConjugate k V h) oL := rfl

/-- Evaluating `orbitTypeFixedFinrank` at `OrbitType.mk L` equals
`Module.finrank k (fixedSubmodule k L V)`. -/
@[simp, grind =]
theorem orbitTypeFixedFinrank_mk {G : Type*} [Group G] (k V : Type*) [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [DistribMulAction G V]
    [SMulCommClass G k V] (L : Subgroup G) :
    orbitTypeFixedFinrank k V (OrbitType.mk L) = Module.finrank k (fixedSubmodule k L V) :=
  card_range_finBasis_eq_finrank k (fixedSubmodule k L V)

/-- At $\bot = (\{1\})$, `orbitTypeFixedFinrank k V ⊥ = Module.finrank k V`. -/
@[simp, grind =]
theorem orbitTypeFixedFinrank_bot {G : Type*} [Group G] (k V : Type*) [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [DistribMulAction G V]
    [SMulCommClass G k V] :
    orbitTypeFixedFinrank k V (⊥ : OrbitType G) = Module.finrank k V := by
  rw [OrbitType.bot_def, orbitTypeFixedFinrank_mk, fixedSubmodule_bot, finrank_top]

/-- Equivalence invariance of `orbitTypeFixedFinrank` under a $G$-equivariant $k$-linear isomorphism
$e : V \simeq_k W$. -/
theorem orbitTypeFixedFinrank_eq_of_equivariant_linearEquiv {G k V W : Type*} [Group G]
    [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [DistribMulAction G V]
    [SMulCommClass G k V]
    [AddCommGroup W] [Module k W] [FiniteDimensional k W] [DistribMulAction G W]
    [SMulCommClass G k W]
    {e : V ≃ₗ[k] W} (he : MulAction.IsEquivariant G e) (oL : OrbitType G) :
    orbitTypeFixedFinrank k V oL = orbitTypeFixedFinrank k W oL := by
  induction oL using OrbitType.ind with
  | h L =>
    rw [orbitTypeFixedFinrank_mk, orbitTypeFixedFinrank_mk]
    let eL : fixedSubmodule k L V ≃ₗ[k] fixedSubmodule k L W :=
      { toFun := fun x ↦ ⟨e x.1, he.mapsTo_fixedSubmodule L x.2⟩
        map_add' := fun x y ↦ Subtype.ext (e.map_add x.1 y.1)
        map_smul' := fun r x ↦ Subtype.ext (e.map_smul r x.1)
        invFun := fun y ↦ ⟨e.symm y.1, he.symm_linearEquiv.mapsTo_fixedSubmodule L y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    exact eL.finrank_eq

/-- For every orbit type $o \in \Phi(G; V)$ occurring in $V \setminus \{0\}$,
`0 < orbitTypeFixedFinrank k V o`. -/
theorem orbitTypeFixedFinrank_pos_of_mem_orbitTypesIn {G k V : Type*} [Group G] [DivisionRing k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    [DistribMulAction G V] [SMulCommClass G k V] {o : OrbitType G} (ho : o ∈ orbitTypesIn G V) :
    0 < orbitTypeFixedFinrank k V o := by
  rcases mem_orbitTypesIn_iff.mp ho with ⟨u, hu, rfl⟩
  rw [orbitTypeFixedFinrank_mk]
  have hu_mem : u ∈ fixedSubmodule k (MulAction.stabilizer G u) V :=
    mem_fixedSubmodule_iff.mpr fun _ hg ↦ hg
  have : Nontrivial (fixedSubmodule k (MulAction.stabilizer G u) V) :=
    ⟨⟨⟨u, hu_mem⟩, 0, fun h ↦ hu (congr_arg Subtype.val h)⟩⟩
  exact Module.finrank_pos

end FixedFinrankAndBasicMap

section BasicDegreeElements

/-- An element $d \in A(G)$ is a basic degree element for a finite-dimensional real
$G$-representation $V$ if $\Phi_L(d) = (-1)^{\dim_{\mathbb{R}} V^{(L)}}$ for every
$o_L = (L) \in \Phi(G)$. -/
def IsBasicDegreeElement (G V : Type*) [Group G] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (d : BurnsideRing G) : Prop :=
  ∀ oL : OrbitType G, BurnsideRing.mark oL d = (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL

/-- Definitional equality for `Dynamics.IsBasicDegreeElement`. -/
theorem isBasicDegreeElement_def (G V : Type*) [Group G] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (d : BurnsideRing G) :
    IsBasicDegreeElement G V d =
      ∀ oL : OrbitType G, BurnsideRing.mark oL d = (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL := rfl

/-- Characterization of `Dynamics.IsBasicDegreeElement` by Burnside marks. -/
@[simp, grind =]
theorem isBasicDegreeElement_iff {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {d : BurnsideRing G} :
    IsBasicDegreeElement G V d ↔
      ∀ oL : OrbitType G, BurnsideRing.mark oL d = (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL :=
  Iff.rfl

/-- Equivalence invariance of `IsBasicDegreeElement` under a $G$-equivariant $\mathbb{R}$-linear
isomorphism $e : V \simeq_{\mathbb{R}} W$. -/
theorem IsBasicDegreeElement.congr_of_equivariant_linearEquiv {G V W : Type*} [Group G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W]
    {e : V ≃ₗ[ℝ] W} (he : MulAction.IsEquivariant G e) {d : BurnsideRing G} :
    IsBasicDegreeElement G V d ↔ IsBasicDegreeElement G W d := by
  simp only [isBasicDegreeElement_iff, orbitTypeFixedFinrank_eq_of_equivariant_linearEquiv he]

section BasicDegreeElementProps

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- Any basic degree element $d \in A(G)$ of a finite-dimensional real $G$-representation $V$ over
a finite group $G$ is unique. -/
theorem IsBasicDegreeElement.unique [Finite G] {d₁ d₂ : BurnsideRing G}
    (hd₁ : IsBasicDegreeElement G V d₁) (hd₂ : IsBasicDegreeElement G V d₂) : d₁ = d₂ :=
  BurnsideRing.mark_injective fun oL ↦ by rw [hd₁ oL, hd₂ oL]

/-- Exact downward recurrence formula for the coefficients of a basic degree element $d \in A(G)$.
-/
theorem IsBasicDegreeElement.coeff_recurrence [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) (oL : OrbitType G) :
    d.coeff oL =
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          d.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) := by
  rw [BurnsideRing.coeff_eq_mark_sub_sum_toFinite d oL, hd oL]

/-- For any basic degree element $d \in A(G)$, $\mathrm{coeff}^G(d) = (-1)^{\dim_{\mathbb{R}} V^G}$.
-/
theorem IsBasicDegreeElement.coeff_top [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) :
    d.coeff ⊤ = (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V (⊤ : OrbitType G) := by
  have hempty : {oK : OrbitType G | (⊤ : OrbitType G) < oK}.toFinite.toFinset = ∅ := by
    ext oK; simp
  rw [hd.coeff_recurrence ⊤, hempty, Finset.sum_empty, sub_zero, OrbitType.weylCard_top,
    Nat.cast_one, Int.ediv_one]

/-- If $V^G = \{0\}$, then $\mathrm{coeff}^G(d) = 1$ for any basic degree element $d \in A(G)$. -/
theorem IsBasicDegreeElement.coeff_top_eq_one_of_fixedSubmodule_eq_bot [Finite G]
    {d : BurnsideRing G} (hd : IsBasicDegreeElement G V d)
    (hbot : fixedSubmodule ℝ (⊤ : Subgroup G) V = ⊥) : d.coeff ⊤ = 1 := by
  rw [hd.coeff_top, OrbitType.top_def, orbitTypeFixedFinrank_mk, hbot, finrank_bot, pow_zero]

/-- Maximal orbit-type relation for a basic degree element $d \in A(G)$: if $o_H < \top$,
$\mathrm{coeff}^G(d) = 1$, and $\mathrm{coeff}^K(d) = 0$ for $o_H < o_K < \top$, then
`d.coeff oH * oH.weylCard = (-1) ^ orbitTypeFixedFinrank ℝ V oH - 1`. -/
theorem IsBasicDegreeElement.coeff_mul_weylCard_eq_of_maximal [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) {oH : OrbitType G} (hlt : oH < ⊤) (htop : d.coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → d.coeff oK = 0) :
    d.coeff oH * (oH.weylCard : ℤ) = (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oH - 1 := by
  classical
  have hmark := BurnsideRing.mark_eq_coeff_mul_weylCard_add_sum d oH
  rw [hd oH] at hmark
  have hsum : (∑ oK ∈ Finset.univ.filter (oH < ·),
      d.coeff oK * (OrbitType.subconjugateCount oH oK : ℤ) * (oK.weylCard : ℤ)) = 1 := by
    have hmem : (⊤ : OrbitType G) ∈ Finset.univ.filter (oH < ·) := by simp [hlt]
    rw [← Finset.add_sum_erase _ _ hmem, htop, OrbitType.subconjugateCount_top,
      OrbitType.weylCard_top]
    have hrest : (∑ oK ∈ (Finset.univ.filter (oH < ·)).erase ⊤,
        d.coeff oK * (OrbitType.subconjugateCount oH oK : ℤ) * (oK.weylCard : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun oK hoK ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hoK
      rw [hmax oK hoK.2 (lt_of_le_of_ne le_top hoK.1), zero_mul, zero_mul]
    rw [hrest]; ring
  linarith

/-- Maximal orbit-type coefficient formula for a basic degree element $d \in A(G)$. -/
theorem IsBasicDegreeElement.coeff_eq_of_maximal [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) {oH : OrbitType G} (hlt : oH < ⊤) (htop : d.coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → d.coeff oK = 0) :
    d.coeff oH = ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oH - 1) / (oH.weylCard : ℤ) := by
  have hpos : (oH.weylCard : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (OrbitType.weylCard_pos oH))
  rw [← hd.coeff_mul_weylCard_eq_of_maximal hlt htop hmax, Int.mul_ediv_cancel _ hpos]

/-- If $o_H < \top$ is a maximal orbit type for $d \in A(G)$ with `d.coeff oH ≠ 0`, then
`Odd (orbitTypeFixedFinrank ℝ V oH)`. -/
theorem IsBasicDegreeElement.odd_orbitTypeFixedFinrank_of_coeff_ne_zero_of_maximal [Finite G]
    {d : BurnsideRing G} (hd : IsBasicDegreeElement G V d) {oH : OrbitType G} (hlt : oH < ⊤)
    (htop : d.coeff ⊤ = 1) (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → d.coeff oK = 0)
    (hne : d.coeff oH ≠ 0) : Odd (orbitTypeFixedFinrank ℝ V oH) := by
  have hmul := hd.coeff_mul_weylCard_eq_of_maximal hlt htop hmax
  by_contra hnot
  rcases Nat.not_odd_iff_even.mp hnot with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, sub_self] at hmul
  have hpos : (oH.weylCard : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (OrbitType.weylCard_pos oH))
  exact hne ((mul_eq_zero.mp hmul).resolve_right hpos)

private lemma coeff_mul_weylCard_eq_neg_two_of_maximal [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) {oH : OrbitType G} (hlt : oH < ⊤) (htop : d.coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → d.coeff oK = 0) (hne : d.coeff oH ≠ 0) :
    d.coeff oH * (oH.weylCard : ℤ) = -2 := by
  have hmul := hd.coeff_mul_weylCard_eq_of_maximal hlt htop hmax
  rcases hd.odd_orbitTypeFixedFinrank_of_coeff_ne_zero_of_maximal hlt htop hmax hne with ⟨k, hk⟩
  have hpow : (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oH = -1 := by
    rw [hk, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one]
  rw [hpow] at hmul; omega

/-- At a maximal orbit type $o_H < \top$ with `d.coeff oH ≠ 0`, `oH.weylCard = 1 ∨ oH.weylCard = 2`.
-/
theorem IsBasicDegreeElement.weylCard_eq_one_or_two_of_coeff_ne_zero_of_maximal [Finite G]
    {d : BurnsideRing G} (hd : IsBasicDegreeElement G V d) {oH : OrbitType G} (hlt : oH < ⊤)
    (htop : d.coeff ⊤ = 1) (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → d.coeff oK = 0)
    (hne : d.coeff oH ≠ 0) : oH.weylCard = 1 ∨ oH.weylCard = 2 := by
  have hmul := coeff_mul_weylCard_eq_neg_two_of_maximal hd hlt htop hmax hne
  have hwpos : 0 < oH.weylCard := OrbitType.weylCard_pos oH
  have hwle : oH.weylCard ≤ 2 := by
    by_contra hgt; rw [not_le] at hgt
    have : d.coeff oH ≤ -1 ∨ 1 ≤ d.coeff oH := by omega
    rcases this with hle | hge <;> nlinarith
  omega

/-- At a maximal orbit type $o_H < \top$ with `d.coeff oH ≠ 0`, `d.coeff oH = -2 ∨ d.coeff oH = -1`.
-/
theorem IsBasicDegreeElement.coeff_eq_neg_two_or_neg_one_of_coeff_ne_zero_of_maximal [Finite G]
    {d : BurnsideRing G} (hd : IsBasicDegreeElement G V d) {oH : OrbitType G} (hlt : oH < ⊤)
    (htop : d.coeff ⊤ = 1) (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → d.coeff oK = 0)
    (hne : d.coeff oH ≠ 0) : d.coeff oH = -2 ∨ d.coeff oH = -1 := by
  have hmul := coeff_mul_weylCard_eq_neg_two_of_maximal hd hlt htop hmax hne
  rcases hd.weylCard_eq_one_or_two_of_coeff_ne_zero_of_maximal hlt htop hmax hne with hw1 | hw2
  · left; rw [hw1] at hmul; omega
  · right; rw [hw2] at hmul; omega

/-- Involutivity of basic degree elements: $d^2 = 1_{A(G)}$. -/
theorem IsBasicDegreeElement.sq_eq_one [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) : d ^ 2 = 1 :=
  BurnsideRing.mark_injective fun oL ↦ by
    rw [sq, BurnsideRing.mark_mul, hd oL, BurnsideRing.mark_one, ← sq, ← pow_mul,
      mul_comm _ 2, pow_mul, neg_one_sq, one_pow]

/-- Multiplicative form of involutivity: `d * d = BurnsideRing.basis ⊤`. -/
theorem IsBasicDegreeElement.mul_self_eq_basis_top [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) : d * d = BurnsideRing.basis ⊤ := by
  rw [← sq, hd.sq_eq_one, BurnsideRing.one_def]

/-- Odd power reduction: if $m$ is odd, then $d^m = d$. -/
theorem IsBasicDegreeElement.pow_of_odd [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) {m : ℕ} (hm : Odd m) : d ^ m = d := by
  rcases hm with ⟨k, rfl⟩
  rw [pow_add, pow_mul, hd.sq_eq_one, one_pow, one_mul, pow_one]

/-- Even power reduction: if $m$ is even, then $d^m = 1_{A(G)}$. -/
theorem IsBasicDegreeElement.pow_of_even [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) {m : ℕ} (hm : Even m) : d ^ m = 1 := by
  rcases hm with ⟨k, rfl⟩
  rw [← two_mul, pow_mul, hd.sq_eq_one, one_pow]

/-- Parity reduction for powers of a basic degree element: `d ^ m = if Odd m then d else 1`. -/
theorem IsBasicDegreeElement.pow_eq_ite_odd [Finite G] {d : BurnsideRing G}
    (hd : IsBasicDegreeElement G V d) (m : ℕ) : d ^ m = if Odd m then d else 1 := by
  split_ifs with hm
  · exact hd.pow_of_odd hm
  · exact hd.pow_of_even (Nat.not_odd_iff_even.mp hm)

variable (V) in
/-- Any $1$-dimensional real vector space $V$ with trivial $G$-action has basic degree element
`-BurnsideRing.basis ⊤`. -/
theorem isBasicDegreeElement_neg_basis_top_of_trivial
    (htriv : ∀ (g : G) (v : V), g • v = v) (hdim : Module.finrank ℝ V = 1) :
    IsBasicDegreeElement G V (-BurnsideRing.basis ⊤) := by
  intro oL
  induction oL using OrbitType.ind with
  | h L =>
    rw [map_neg, BurnsideRing.mark_basis_top, orbitTypeFixedFinrank_mk]
    have htop : fixedSubmodule ℝ L V = ⊤ := by
      ext x; simp only [mem_fixedSubmodule_iff, Submodule.mem_top, iff_true]
      exact fun g _ ↦ htriv g x
    rw [htop, finrank_top, hdim, pow_one]

variable (V) in
/-- $0 \in A(G)$ is never a basic degree element for any finite-dimensional real
$G$-representation $V$. -/
theorem not_isBasicDegreeElement_zero : ¬ IsBasicDegreeElement G V 0 := by
  intro h
  have htop := h ⊤
  rw [map_zero] at htop
  exact pow_ne_zero (orbitTypeFixedFinrank ℝ V ⊤) (by decide) htop.symm

/-- For any finite-dimensional real $G$-representation $V$ of odd dimension, $1_{A(G)}$ is not a
basic degree element. -/
theorem not_isBasicDegreeElement_one_of_odd_finrank (hodd : Odd (Module.finrank ℝ V)) :
    ¬ IsBasicDegreeElement G V 1 := by
  intro h
  have hbot := h ⊥
  rcases hodd with ⟨k, hk⟩
  rw [BurnsideRing.mark_one, orbitTypeFixedFinrank_bot, hk, pow_add, pow_mul, neg_one_sq,
    one_pow, one_mul, pow_one] at hbot
  omega

end BasicDegreeElementProps

/-- Direct product parity reduction: if $d_j^2 = 1$ for all $j \in s$, then $\prod_{j \in s}
d_j^{m_j}$ reduces to the product over $j \in s$ with `Odd (m j)`. -/
theorem basicDegree_prod_pow_eq_prod_filter_odd {G ι : Type*} [Group G] [Finite G] (s : Finset ι)
    (degV : ι → BurnsideRing G) (hsq : ∀ j ∈ s, degV j ^ 2 = 1) (m : ι → ℕ) :
    ∏ j ∈ s, degV j ^ m j = ∏ j ∈ s.filter (fun j ↦ Odd (m j)), degV j := by
  rw [← Finset.prod_filter_mul_prod_filter_not s (fun j ↦ Odd (m j))]
  have heven : (∏ j ∈ s.filter (fun j ↦ ¬ Odd (m j)), degV j ^ m j) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    simp only [Finset.mem_filter] at hj
    rcases Nat.not_odd_iff_even.mp hj.2 with ⟨k, hk⟩
    rw [hk, ← two_mul, pow_mul, hsq j hj.1, one_pow]
  rw [heven, mul_one]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_filter] at hj
  rcases hj.2 with ⟨k, hk⟩
  rw [hk, pow_add, pow_mul, hsq j hj.1, one_pow, one_mul, pow_one]

/-- Odd-multiplicity product expansion across isotypic components and negative eigenvalues. -/
theorem basicDegree_product_expansion_odd_filter {G : Type*} [Group G] [Finite G] {r : ℕ}
    (degV : Fin r → BurnsideRing G) (hsq : ∀ i : Fin r, degV i ^ 2 = 1)
    (negSpec : Fin r → Finset ℝ) (mult : Fin r → ℝ → ℕ) (eps₀ : ℤ) :
    eps₀ • (∏ i : Fin r, ∏ μ ∈ negSpec i, degV i ^ mult i μ) =
      eps₀ • (∏ i : Fin r, ∏ _ ∈ (negSpec i).filter (fun μ ↦ Odd (mult i μ)), degV i) := by
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦
    basicDegree_prod_pow_eq_prod_filter_odd (negSpec i) (fun _ ↦ degV i) (fun _ _ ↦ hsq i) (mult i)

end BasicDegreeElements

section CanonicalBasicDegree

/-- The canonical basic degree $\deg_V \in A(G)$ of a finite-dimensional real $G$-representation
$V$ over a finite group $G$, reconstructed via `BurnsideRing.ofMarks` from
$(-1)^{\dim_{\mathbb{R}} V^{(L)}}$. -/
noncomputable def canonicalBasicDegree (G V : Type*) [Group G] [Finite G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] : BurnsideRing G :=
  BurnsideRing.ofMarks fun oL ↦ (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL

/-- Definitional equality for `Dynamics.canonicalBasicDegree`. -/
theorem canonicalBasicDegree_def (G V : Type*) [Group G] [Finite G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [DistribMulAction G V] [SMulCommClass G ℝ V] :
    canonicalBasicDegree G V =
      BurnsideRing.ofMarks fun oL ↦ (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL := rfl

/-- Equivalence invariance of `canonicalBasicDegree` under a $G$-equivariant $\mathbb{R}$-linear
isomorphism $e : V \simeq_{\mathbb{R}} W$. -/
theorem canonicalBasicDegree_congr_of_equivariant_linearEquiv {G V W : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] [DistribMulAction G W]
    [SMulCommClass G ℝ W]
    {e : V ≃ₗ[ℝ] W} (he : MulAction.IsEquivariant G e) :
    canonicalBasicDegree G V = canonicalBasicDegree G W := by
  simp only [canonicalBasicDegree, orbitTypeFixedFinrank_eq_of_equivariant_linearEquiv he]

section RegularDegreeBridge

variable {G V : Type*} [Group G] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [DistribMulAction G V] [SMulCommClass G ℝ V]

/-- On any domain $\Omega \subseteq V$ containing $0$, the regular fixed-point degree of
`basicMap V` at $H \le G$ equals `(-1) ^ Module.finrank ℝ (fixedSubmodule ℝ H V)`. -/
theorem fixedPointRegularDegreeSubgroup_basicMap_of_zero_mem (H : Subgroup G) {Ω : Set V}
    (h0 : (0 : V) ∈ Ω) :
    fixedPointRegularDegreeSubgroup G V H (basicMap V) Ω =
      (-1 : ℤ) ^ Module.finrank ℝ (fixedSubmodule ℝ H V) := by
  have hZ : {x : V | x ∈ Ω ∩ MulAction.fixedPointsSet H V ∧ basicMap V x = 0} = {(0 : V)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, MulAction.mem_fixedPointsSet_iff,
      basicMap_apply, neg_eq_zero, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨⟨hx ▸ h0, hx ▸ fun g _ ↦ smul_zero g⟩, hx⟩⟩
  rw [fixedPointRegularDegreeSubgroup_eq_finsum_mem, hZ, finsum_mem_singleton, basicMap_def]
  exact fixedJacobianSign_neg H 0

/-- On any domain $\Omega \subseteq V$ containing $0$,
`fixedPointRegularDegree G V oL (basicMap V) Ω = (-1) ^ orbitTypeFixedFinrank ℝ V oL`. -/
theorem fixedPointRegularDegree_basicMap_of_zero_mem (oL : OrbitType G) {Ω : Set V}
    (h0 : (0 : V) ∈ Ω) :
    fixedPointRegularDegree G V oL (basicMap V) Ω = (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL := by
  have hmk : OrbitType.mk oL.out = oL := OrbitType.mk_out oL
  conv_rhs => rw [← hmk, orbitTypeFixedFinrank_mk]
  exact fixedPointRegularDegreeSubgroup_basicMap_of_zero_mem oL.out h0

/-- On any domain $\Omega \subseteq V$ containing $0$, `regularEquivariantDegree G V (basicMap V) Ω`
equals `canonicalBasicDegree G V`. -/
theorem regularEquivariantDegree_basicMap_of_zero_mem [Finite G] {Ω : Set V} (h0 : (0 : V) ∈ Ω) :
    regularEquivariantDegree G V (basicMap V) Ω = canonicalBasicDegree G V := by
  rw [regularEquivariantDegree_eq_ofMarks, canonicalBasicDegree_def]
  congr 1; ext oL
  exact fixedPointRegularDegree_basicMap_of_zero_mem oL h0

variable (V) in
/-- On $B_1(0) \subseteq V$, `regularEquivariantDegree G V (basicMap V) (Metric.ball 0 1)` equals
`canonicalBasicDegree G V`. -/
@[simp, grind =]
theorem regularEquivariantDegree_basicMap_ball [Finite G] :
    regularEquivariantDegree G V (basicMap V) (Metric.ball (0 : V) 1) =
      canonicalBasicDegree G V :=
  regularEquivariantDegree_basicMap_of_zero_mem (Metric.mem_ball_self zero_lt_one)

end RegularDegreeBridge

section CanonicalBasicDegreeProps

variable {G : Type*} [Group G] [Finite G]

/-- Unconditional downward recurrence formula for `(canonicalBasicDegree G V).coeff oL`. -/
theorem canonicalBasicDegree_coeff_recurrence (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] (oL : OrbitType G) :
    (canonicalBasicDegree G V).coeff oL =
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
      (oL.weylCard : ℤ) :=
  BurnsideRing.coeff_ofMarks_recurrence_toFinite _ oL

/-- Unconditional leading $(G)$-coefficient of `canonicalBasicDegree`:
`(canonicalBasicDegree G V).coeff ⊤ = (-1) ^ orbitTypeFixedFinrank ℝ V ⊤`. -/
theorem canonicalBasicDegree_coeff_top (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] :
    (canonicalBasicDegree G V).coeff ⊤ =
      (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V (⊤ : OrbitType G) := by
  have hempty : {oK : OrbitType G | (⊤ : OrbitType G) < oK}.toFinite.toFinset = ∅ := by
    ext oK; simp
  rw [canonicalBasicDegree_coeff_recurrence V ⊤, hempty, Finset.sum_empty, sub_zero,
    OrbitType.weylCard_top, Nat.cast_one, Int.ediv_one]

/-- When $V^G = \{0\}$, `(canonicalBasicDegree G V).coeff ⊤ = 1`. -/
theorem canonicalBasicDegree_coeff_top_eq_one_of_fixedSubmodule_eq_bot (V : Type*) [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hbot : fixedSubmodule ℝ (⊤ : Subgroup G) V = ⊥) :
    (canonicalBasicDegree G V).coeff ⊤ = 1 := by
  rw [canonicalBasicDegree_coeff_top, OrbitType.top_def, orbitTypeFixedFinrank_mk,
    hbot, finrank_bot, pow_zero]

/-- Unconditional Euclidean-division coefficient formula at a maximal orbit type for
`canonicalBasicDegree`. -/
theorem canonicalBasicDegree_maximal_coeff_eq_div (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V] {oH : OrbitType G}
    (hlt : oH < ⊤) (htop : (canonicalBasicDegree G V).coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → (canonicalBasicDegree G V).coeff oK = 0) :
    (canonicalBasicDegree G V).coeff oH =
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oH - 1) / (oH.weylCard : ℤ) := by
  rw [canonicalBasicDegree_coeff_recurrence V oH]
  classical
  have hfilt : {oK : OrbitType G | oH < oK}.toFinite.toFinset = Finset.univ.filter (oH < ·) := by
    ext oK; simp
  rw [hfilt]
  have hsum : (∑ oK ∈ Finset.univ.filter (oH < ·), (canonicalBasicDegree G V).coeff oK *
      (OrbitType.subconjugateCount oH oK : ℤ) * (oK.weylCard : ℤ)) = 1 := by
    have hmem : (⊤ : OrbitType G) ∈ Finset.univ.filter (oH < ·) := by simp [hlt]
    rw [← Finset.add_sum_erase _ _ hmem, htop, OrbitType.subconjugateCount_top,
      OrbitType.weylCard_top]
    have hrest : (∑ oK ∈ (Finset.univ.filter (oH < ·)).erase ⊤,
        (canonicalBasicDegree G V).coeff oK *
          (OrbitType.subconjugateCount oH oK : ℤ) * (oK.weylCard : ℤ)) = 0 := by
      refine Finset.sum_eq_zero fun oK hoK ↦ ?_
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hoK
      rw [hmax oK hoK.2 (lt_of_le_of_ne le_top hoK.1), zero_mul, zero_mul]
    rw [hrest]; ring
  rw [hsum]

/-- Parity consequence at a maximal orbit type of `canonicalBasicDegree`. -/
theorem canonicalBasicDegree_odd_orbitTypeFixedFinrank_of_coeff_ne_zero_of_maximal
    (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V]
    [SMulCommClass G ℝ V] {oH : OrbitType G} (hlt : oH < ⊤)
    (htop : (canonicalBasicDegree G V).coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → (canonicalBasicDegree G V).coeff oK = 0)
    (hne : (canonicalBasicDegree G V).coeff oH ≠ 0) : Odd (orbitTypeFixedFinrank ℝ V oH) := by
  have heq := canonicalBasicDegree_maximal_coeff_eq_div V hlt htop hmax
  by_contra hnot
  rcases Nat.not_odd_iff_even.mp hnot with ⟨k, hk⟩
  rw [hk, ← two_mul, pow_mul, neg_one_sq, one_pow, sub_self, Int.zero_ediv] at heq
  exact hne heq

/-- When `oL ↦ (-1) ^ orbitTypeFixedFinrank ℝ V oL` satisfies `BurnsideRing.IsMarkFunction`,
`canonicalBasicDegree G V` satisfies `IsBasicDegreeElement`. -/
theorem isBasicDegreeElement_canonicalBasicDegree_of_isMarkFunction (V : Type*) [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    [BurnsideRing.IsMarkFunction (fun oL : OrbitType G ↦ (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL)] :
    IsBasicDegreeElement G V (canonicalBasicDegree G V) :=
  fun oL ↦ BurnsideRing.mark_ofMarks oL

/-- Under the Burnside divisibility congruence on fixed-point dimensions, `canonicalBasicDegree`
satisfies `IsBasicDegreeElement`. -/
theorem isBasicDegreeElement_canonicalBasicDegree {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ))) :
    IsBasicDegreeElement G V (canonicalBasicDegree G V) := by
  classical
  have hm : BurnsideRing.IsMarkFunction
      (fun o : OrbitType G ↦ (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V o) := by
    refine BurnsideRing.isMarkFunction_iff.mpr fun o ↦ ?_
    have hfilt : {oK : OrbitType G | o < oK}.toFinite.toFinset = Finset.univ.filter (o < ·) := by
      ext oK; simp
    rw [← hfilt, ← canonicalBasicDegree_def]
    exact hdiv o
  exact fun oL ↦ BurnsideRing.mark_ofMarks (hm := hm) oL

/-- Exact multiplicative identity at a maximal orbit type of `canonicalBasicDegree` under the
Burnside divisibility congruence. -/
theorem canonicalBasicDegree_maximal_coeff_mul_weylCard {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)))
    {oH : OrbitType G} (hlt : oH < ⊤) (htop : (canonicalBasicDegree G V).coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → (canonicalBasicDegree G V).coeff oK = 0) :
    (canonicalBasicDegree G V).coeff oH * (oH.weylCard : ℤ) =
      (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oH - 1 :=
  (isBasicDegreeElement_canonicalBasicDegree hdiv).coeff_mul_weylCard_eq_of_maximal hlt htop hmax

/-- Exact Weyl-group divisibility at a maximal orbit type under the Burnside divisibility
congruence. -/
theorem canonicalBasicDegree_weylCard_dvd_of_maximal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)))
    {oH : OrbitType G} (hlt : oH < ⊤) (htop : (canonicalBasicDegree G V).coeff ⊤ = 1)
    (hmax : ∀ oK : OrbitType G, oH < oK → oK < ⊤ → (canonicalBasicDegree G V).coeff oK = 0) :
    (oH.weylCard : ℤ) ∣ ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oH - 1) :=
  ⟨(canonicalBasicDegree G V).coeff oH, by
    rw [mul_comm, canonicalBasicDegree_maximal_coeff_mul_weylCard hdiv hlt htop hmax]⟩

/-- For any finite-dimensional real $G$-representation $V$ with trivial $G$-action,
`canonicalBasicDegree G V = ((-1) ^ Module.finrank ℝ V) • BurnsideRing.basis ⊤`. -/
theorem canonicalBasicDegree_eq_of_trivial (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (htriv : ∀ (g : G) (v : V), g • v = v) :
    canonicalBasicDegree G V = ((-1 : ℤ) ^ Module.finrank ℝ V) • BurnsideRing.basis ⊤ := by
  have hmark : (fun oL : OrbitType G ↦ (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL) =
      fun oL : OrbitType G ↦
        BurnsideRing.mark oL (((-1 : ℤ) ^ Module.finrank ℝ V) • BurnsideRing.basis ⊤) := by
    ext oL
    induction oL using OrbitType.ind with
    | h L =>
      have htop : fixedSubmodule ℝ L V = ⊤ := by
        ext x; simp only [mem_fixedSubmodule_iff, Submodule.mem_top, iff_true]
        exact fun g _ ↦ htriv g x
      rw [orbitTypeFixedFinrank_mk, htop, finrank_top, map_zsmul, BurnsideRing.mark_basis_top,
        smul_eq_mul, mul_one]
  rw [canonicalBasicDegree_def, hmark, BurnsideRing.ofMarks_mark]

/-- For any finite-dimensional real $G$-representation $V$ with trivial $G$-action,
`canonicalBasicDegree G V` satisfies `IsBasicDegreeElement`. -/
theorem isBasicDegreeElement_canonicalBasicDegree_of_trivial (V : Type*) [AddCommGroup V]
    [Module ℝ V] [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (htriv : ∀ (g : G) (v : V), g • v = v) :
    IsBasicDegreeElement G V (canonicalBasicDegree G V) := by
  intro oL
  rw [canonicalBasicDegree_eq_of_trivial V htriv]
  induction oL using OrbitType.ind with
  | h L =>
    have htop : fixedSubmodule ℝ L V = ⊤ := by
      ext x; simp only [mem_fixedSubmodule_iff, Submodule.mem_top, iff_true]
      exact fun g _ ↦ htriv g x
    rw [orbitTypeFixedFinrank_mk, htop, finrank_top, map_zsmul, BurnsideRing.mark_basis_top,
      smul_eq_mul, mul_one]

/-- For any finite-dimensional real $G$-representation $V$ with trivial $G$-action,
`(canonicalBasicDegree G V) ^ 2 = 1`. -/
theorem canonicalBasicDegree_sq_eq_one_of_trivial (V : Type*) [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (htriv : ∀ (g : G) (v : V), g • v = v) : (canonicalBasicDegree G V) ^ 2 = 1 :=
  (isBasicDegreeElement_canonicalBasicDegree_of_trivial V htriv).sq_eq_one

/-- Involutive property `(canonicalBasicDegree G V) ^ 2 = 1` under the Burnside divisibility
congruence. -/
theorem canonicalBasicDegree_sq_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ))) :
    (canonicalBasicDegree G V) ^ 2 = 1 :=
  (isBasicDegreeElement_canonicalBasicDegree hdiv).sq_eq_one

/-- Multiplicative involutive form `canonicalBasicDegree G V * canonicalBasicDegree G V =
BurnsideRing.basis ⊤` under the Burnside divisibility congruence. -/
theorem canonicalBasicDegree_mul_self_eq_basis_top {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ))) :
    canonicalBasicDegree G V * canonicalBasicDegree G V = BurnsideRing.basis ⊤ :=
  (isBasicDegreeElement_canonicalBasicDegree hdiv).mul_self_eq_basis_top

/-- Parity power reduction for `canonicalBasicDegree` under the Burnside divisibility congruence. -/
theorem canonicalBasicDegree_pow_eq_ite_odd {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] [DistribMulAction G V] [SMulCommClass G ℝ V]
    (hdiv : ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ V oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G V).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ))) (m : ℕ) :
    canonicalBasicDegree G V ^ m = if Odd m then canonicalBasicDegree G V else 1 :=
  (isBasicDegreeElement_canonicalBasicDegree hdiv).pow_eq_ite_odd m

/-- Odd-multiplicity product expansion for `canonicalBasicDegree` across an $r$-tuple of
finite-dimensional representations satisfying the Burnside divisibility congruence. -/
theorem canonicalBasicDegree_product_expansion_odd_filter {r : ℕ} (V : Fin r → Type*)
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] [∀ i, FiniteDimensional ℝ (V i)]
    [∀ i, DistribMulAction G (V i)] [∀ i, SMulCommClass G ℝ (V i)]
    (hdiv : ∀ (i : Fin r) (oL : OrbitType G), (oL.weylCard : ℤ) ∣
      ((-1 : ℤ) ^ orbitTypeFixedFinrank ℝ (V i) oL -
        ∑ oK ∈ {oK : OrbitType G | oL < oK}.toFinite.toFinset,
          (canonicalBasicDegree G (V i)).coeff oK *
            (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)))
    (negSpec : Fin r → Finset ℝ) (mult : Fin r → ℝ → ℕ) (eps₀ : ℤ) :
    eps₀ • (∏ i : Fin r, ∏ μ ∈ negSpec i, canonicalBasicDegree G (V i) ^ mult i μ) =
      eps₀ • (∏ i : Fin r,
        ∏ _ ∈ (negSpec i).filter (fun μ ↦ Odd (mult i μ)), canonicalBasicDegree G (V i)) :=
  basicDegree_product_expansion_odd_filter (fun i ↦ canonicalBasicDegree G (V i))
    (fun i ↦ canonicalBasicDegree_sq_eq_one (hdiv i)) negSpec mult eps₀

end CanonicalBasicDegreeProps

section ReflectionWitnesses

/-- Every subgroup of $\mathbb{Z}^\times \cong \mathbb{Z}/2\mathbb{Z}$ is $\bot$ or $\top$. -/
theorem subgroup_units_int_eq_bot_or_top (H : Subgroup ℤˣ) : H = ⊥ ∨ H = ⊤ := by
  by_cases h : (-1 : ℤˣ) ∈ H
  · right; ext x; simp only [Subgroup.mem_top, iff_true]
    rcases Int.units_eq_one_or x with rfl | rfl
    · exact H.one_mem
    · exact h
  · left; ext x; simp only [Subgroup.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ H.one_mem⟩
    rcases Int.units_eq_one_or x with rfl | rfl
    · rfl
    · exact (h hx).elim

/-- Every orbit type in $\Phi(\mathbb{Z}^\times)$ is $\bot$ or $\top$. -/
theorem orbitType_units_int_eq_bot_or_top (o : OrbitType ℤˣ) : o = ⊥ ∨ o = ⊤ := by
  induction o using OrbitType.ind with
  | h H =>
    rcases subgroup_units_int_eq_bot_or_top H with rfl | rfl
    · exact Or.inl OrbitType.bot_def.symm
    · exact Or.inr OrbitType.top_def.symm

/-- Under $\mathbb{Z}^\times$ acting on $\mathbb{R}$, the free orbit type $\bot$ belongs to
`orbitTypesIn ℤˣ ℝ`. -/
theorem bot_mem_orbitTypesIn_units_int_real : (⊥ : OrbitType ℤˣ) ∈ orbitTypesIn ℤˣ ℝ := by
  rw [mem_orbitTypesIn_iff]
  refine ⟨1, one_ne_zero, ?_⟩
  have hstab : MulAction.stabilizer ℤˣ (1 : ℝ) = ⊥ := by
    ext g; simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    rcases Int.units_eq_one_or g with rfl | rfl <;> norm_num [Units.smul_def]
  rw [hstab, OrbitType.bot_def]

/-- Under $\mathbb{Z}^\times$ acting on $\mathbb{R}$, the fixed orbit type $\top$ does not belong to
`orbitTypesIn ℤˣ ℝ`. -/
theorem top_notMem_orbitTypesIn_units_int_real : (⊤ : OrbitType ℤˣ) ∉ orbitTypesIn ℤˣ ℝ := by
  rintro ⟨u, hu, heq⟩
  rw [OrbitType.top_def, OrbitType.mk_eq_mk_iff] at heq
  rcases Subgroup.isConjugate_iff.mp (Subgroup.isConjugate_symm heq) with ⟨g, hg⟩
  have hle : (⊤ : Subgroup ℤˣ) ≤ MulAction.stabilizer ℤˣ u := by
    rw [← hg]; exact fun _ _ ↦ Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr trivial
  exact hu (fixedPointsSet_top_units_int_real
    (MulAction.mem_fixedPointsSet_iff_le_stabilizer.mpr hle))

/-- On the reflection representation $V = \mathbb{R}$ of $G = \mathbb{Z}^\times$,
`fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ = ⊥`. -/
@[simp, grind =]
theorem fixedSubmodule_top_units_int_real : fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ = ⊥ := by
  ext x; simp only [Submodule.mem_bot]
  exact ⟨fun hx ↦ fixedPointsSet_top_units_int_real (coe_fixedSubmodule ℝ (⊤ : Subgroup ℤˣ) ℝ ▸ hx),
    fun hx ↦ hx ▸ (fixedSubmodule ℝ ⊤ ℝ).zero_mem⟩

/-- On $V = \mathbb{R}$ under $G = \mathbb{Z}^\times$, `BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥`
has mark `(-1) ^ orbitTypeFixedFinrank ℝ ℝ oL` at every $oL \in \Phi(\mathbb{Z}^\times)$. -/
theorem mark_basis_top_sub_basis_bot_units_int (oL : OrbitType ℤˣ) :
    BurnsideRing.mark oL (BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥) =
      (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ ℝ oL := by
  rcases orbitType_units_int_eq_bot_or_top oL with rfl | rfl
  · have hcard : Nat.card ℤˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
    rw [map_sub, BurnsideRing.mark_basis_top, BurnsideRing.mark_basis,
      OrbitType.subconjugateCount_self, OrbitType.weylCard_bot, hcard, orbitTypeFixedFinrank_bot,
      Module.finrank_self]
    norm_num
  · have hnotle : ¬ ((⊤ : OrbitType ℤˣ) ≤ ⊥) := by
      rw [OrbitType.top_def, OrbitType.bot_def, OrbitType.mk_le_mk_iff]
      rintro ⟨g, hg⟩
      have hneg1 : (-1 : ℤˣ) ∈ (⊥ : Subgroup ℤˣ) :=
        hg (Subgroup.mem_pointwise_smul_iff_inv_smul_mem.mpr trivial)
      simp at hneg1
    rw [map_sub, BurnsideRing.mark_basis_top, BurnsideRing.mark_basis,
      OrbitType.subconjugateCount_eq_zero_of_not_le hnotle, OrbitType.top_def,
      orbitTypeFixedFinrank_mk, fixedSubmodule_top_units_int_real, finrank_bot]
    norm_num

/-- On $V = \mathbb{R}$ under $G = \mathbb{Z}^\times$, `BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥`
satisfies `IsBasicDegreeElement`. -/
theorem isBasicDegreeElement_units_int_real :
    IsBasicDegreeElement ℤˣ ℝ (BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥) :=
  mark_basis_top_sub_basis_bot_units_int

/-- Explicit evaluation on the reflection representation $V = \mathbb{R}$ of
$G = \mathbb{Z}^\times$: `canonicalBasicDegree ℤˣ ℝ = BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥`.
-/
theorem canonicalBasicDegree_units_int_real :
    canonicalBasicDegree ℤˣ ℝ = BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥ := by
  have hmark : (fun oL : OrbitType ℤˣ ↦ (-1 : ℤ) ^ orbitTypeFixedFinrank ℝ ℝ oL) =
      fun oL : OrbitType ℤˣ ↦
        BurnsideRing.mark oL (BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥) :=
    funext fun oL ↦ (mark_basis_top_sub_basis_bot_units_int oL).symm
  rw [canonicalBasicDegree_def, hmark, BurnsideRing.ofMarks_mark]

/-- On $V = \mathbb{R}$ under $G = \mathbb{Z}^\times$, `(canonicalBasicDegree ℤˣ ℝ) ^ 2 = 1`. -/
theorem canonicalBasicDegree_units_int_real_sq : (canonicalBasicDegree ℤˣ ℝ) ^ 2 = 1 := by
  rw [canonicalBasicDegree_units_int_real]
  exact isBasicDegreeElement_units_int_real.sq_eq_one

/-- Positive non-vacuity witness for `IsBasicDegreeElement` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_isBasicDegreeElement :
    ∃ d : BurnsideRing ℤˣ, d ≠ 1 ∧ IsBasicDegreeElement ℤˣ ℝ d := by
  refine ⟨BurnsideRing.basis ⊤ - BurnsideRing.basis ⊥, ?_, isBasicDegreeElement_units_int_real⟩
  intro h1
  exact not_isBasicDegreeElement_one_of_odd_finrank (G := ℤˣ) (V := ℝ)
    (by rw [Module.finrank_self]; exact odd_one) (h1 ▸ isBasicDegreeElement_units_int_real)

/-- Negative non-tautology witness for `IsBasicDegreeElement` under $\mathbb{Z}^\times$ on
$\mathbb{R}$. -/
theorem exists_not_isBasicDegreeElement :
    ∃ d : BurnsideRing ℤˣ, ¬ IsBasicDegreeElement ℤˣ ℝ d :=
  ⟨0, not_isBasicDegreeElement_zero ℝ⟩

end ReflectionWitnesses

end CanonicalBasicDegree

end Dynamics
