module

public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.Module.Torsion.QuotientLinearMap

/-!
# Bernstein Centers, Jacquet–Emerton Fiber Adjunction, and Fredholm Polynomials

Algebraic foundations for cuspidal Bernstein centers, Jacquet–Emerton fiber Hom-spaces,
ideal-power torsion submodules, and Fredholm polynomials:
* **Unramified twist stabilizers and Bernstein components**: $\mathrm{Stab}_U(\pi) = U \cap
  \mathrm{Stab}_G(\pi)$, `AutomorphicForm.IsBernsteinComponent`, constancy of stabilizers across
  Bernstein components over commutative $G$, and `AutomorphicForm.IsCentralCharEquivariant`;
* **Cuspidal Bernstein subalgebras**: `AutomorphicForm.laurentSubalgebraOfAddSubgroup` $E[L] \le
  E[M]$, `AutomorphicForm.cuspidalBernsteinSubalgebra` $E[m_0\mathbb{Z}] \le E[\mathbb{Z}]$,
  `AutomorphicForm.cuspidalBernsteinAlgEquiv`, and primitive-root scaling invariance via
  `AutomorphicForm.laurentScaleEnd`;
* **Jacquet–Emerton fiber adjunction**: the $E$-linear fiber isomorphism
  `AutomorphicForm.jacquetEmertonFiberEquiv` (built on `Submodule.torsionBySet`,
  `Ideal.primaryComponent`, and `Ideal.quotientLinearMapEquivTorsionBySet`);
* **Fredholm polynomials**: `AutomorphicForm.IsFredholmPolynomial` ($P(0) \in S^\times$),
  multiplicative closure, `AutomorphicForm.fredholmPolyProd`, and explicit root units
  `AutomorphicForm.IsFredholmPolynomial.unitOfAevalEqZero` and
  `AutomorphicForm.IsFredholmPolynomial.rootUnit`.

## Main declarations

- `AutomorphicForm.unramifiedTwistStabilizer`, `AutomorphicForm.IsBernsteinComponent`,
  `AutomorphicForm.IsCentralCharEquivariant`,
  `AutomorphicForm.IsBernsteinComponent.stabilizer_eq`,
  `AutomorphicForm.IsBernsteinComponent.unramifiedTwistStabilizer_eq`,
  `AutomorphicForm.IsCentralCharEquivariant.stabilizer_le_ker_pow`
- `AutomorphicForm.laurentSubalgebraOfAddSubgroup`,
  `AutomorphicForm.cuspidalBernsteinSubalgebra`, `AutomorphicForm.cuspidalBernsteinHom`,
  `AutomorphicForm.cuspidalBernsteinAlgEquiv`, `AutomorphicForm.laurentScaleEnd`,
  `AutomorphicForm.mem_cuspidalBernsteinSubalgebra_iff_laurentScaleEnd_eq_self`
- `AutomorphicForm.jacquetEmertonFiberEquiv`,
  `AutomorphicForm.torsionBySet_le_primaryComponent`
- `AutomorphicForm.IsFredholmPolynomial`, `AutomorphicForm.fredholmPolyProd`,
  `AutomorphicForm.IsFredholmPolynomial.unitOfAevalEqZero`,
  `AutomorphicForm.IsFredholmPolynomial.rootUnit`,
  `AutomorphicForm.isUnit_of_aeval_fredholmPolyProd_eq_zero`
-/

@[expose] public section

namespace AutomorphicForm

/-! ### 1. Unramified Twist Stabilizers and Bernstein Components -/

section BernsteinComponent

/-- For a group $G$ acting on a type $X$, a subgroup $U \le G$, and a point $\pi \in X$, the
unramified twist stabilizer is $\mathrm{Stab}_U(\pi) := U \cap \mathrm{Stab}_G(\pi) \le G$. -/
def unramifiedTwistStabilizer {G X : Type*} [Group G] [MulAction G X] (U : Subgroup G) (π : X) :
    Subgroup G :=
  U ⊓ MulAction.stabilizer G π

/-- Definitional equation for `AutomorphicForm.unramifiedTwistStabilizer`. -/
lemma unramifiedTwistStabilizer_def {G X : Type*} [Group G] [MulAction G X]
    (U : Subgroup G) (π : X) :
    unramifiedTwistStabilizer U π = U ⊓ MulAction.stabilizer G π := rfl

/-- Membership criterion for `AutomorphicForm.unramifiedTwistStabilizer`. -/
@[simp, grind =]
lemma mem_unramifiedTwistStabilizer_iff {G X : Type*} [Group G] [MulAction G X] {U : Subgroup G}
    {π : X} {g : G} :
    g ∈ unramifiedTwistStabilizer U π ↔ g ∈ U ∧ g • π = π := Iff.rfl

/-- Over a commutative group $G$ acting on $X$, the unramified twist stabilizer is invariant under
all $G$-twists: $\mathrm{Stab}_U(g \cdot \pi) = \mathrm{Stab}_U(\pi)$. -/
@[simp, grind =]
theorem unramifiedTwistStabilizer_smul_eq {G X : Type*} [CommGroup G] [MulAction G X]
    (U : Subgroup G) (g : G) (π : X) :
    unramifiedTwistStabilizer U (g • π) = unramifiedTwistStabilizer U π := by
  ext h
  simp only [mem_unramifiedTwistStabilizer_iff]
  rw [smul_comm, (MulAction.injective g).eq_iff]

/-- A subset $\Omega \subseteq X$ is a Bernstein component relative to a subgroup $U \le G$ if
$\Omega = U \cdot \pi_0$ for some $\pi_0 \in X$. -/
def IsBernsteinComponent {G X : Type*} [Group G] [MulAction G X] (U : Subgroup G) (Ω : Set X) :
    Prop :=
  ∃ π₀ : X, Ω = MulAction.orbit U π₀

/-- Characterization of `AutomorphicForm.IsBernsteinComponent`. -/
@[simp, grind =]
lemma isBernsteinComponent_iff {G X : Type*} [Group G] [MulAction G X] {U : Subgroup G}
    {Ω : Set X} :
    IsBernsteinComponent U Ω ↔ ∃ π₀ : X, Ω = MulAction.orbit U π₀ := Iff.rfl

/-- Across any Bernstein component $\Omega = U \cdot \pi_0$ under the action of a commutative
group $G$, the full stabilizer $\mathrm{Stab}_G(\pi)$ is constant. -/
theorem IsBernsteinComponent.stabilizer_eq {G X : Type*} [CommGroup G] [MulAction G X]
    {U : Subgroup G} {Ω : Set X} (hΩ : IsBernsteinComponent U Ω) {π₁ π₂ : X} (h₁ : π₁ ∈ Ω)
    (h₂ : π₂ ∈ Ω) :
    MulAction.stabilizer G π₁ = MulAction.stabilizer G π₂ := by
  rcases hΩ with ⟨π₀, rfl⟩
  rcases MulAction.mem_orbit_iff.mp h₁ with ⟨u₁, rfl⟩
  rcases MulAction.mem_orbit_iff.mp h₂ with ⟨u₂, rfl⟩
  ext g
  simp only [MulAction.mem_stabilizer_iff, Subgroup.smul_def]
  rw [smul_comm g (u₁ : G), (MulAction.injective (u₁ : G)).eq_iff,
    smul_comm g (u₂ : G), (MulAction.injective (u₂ : G)).eq_iff]

/-- Across any Bernstein component $\Omega = U \cdot \pi_0$ under the action of a commutative
group $G$, the unramified twist stabilizer $\mathrm{Stab}_U(\pi)$ is constant. -/
theorem IsBernsteinComponent.unramifiedTwistStabilizer_eq {G X : Type*} [CommGroup G]
    [MulAction G X] {U : Subgroup G} {Ω : Set X} (hΩ : IsBernsteinComponent U Ω) {π₁ π₂ : X}
    (h₁ : π₁ ∈ Ω) (h₂ : π₂ ∈ Ω) :
    unramifiedTwistStabilizer U π₁ = unramifiedTwistStabilizer U π₂ := by
  rw [unramifiedTwistStabilizer, unramifiedTwistStabilizer, hΩ.stabilizer_eq h₁ h₂]

/-- Positive non-vacuity witness for `AutomorphicForm.IsBernsteinComponent` on `Multiplicative`
over $\mathbb{Z}$ with proper nontrivial subgroup $U = 2\mathbb{Z}$ ($\bot < U < \top$). -/
theorem exists_isBernsteinComponent :
    ∃ (U : Set.Ioo (⊥ : Subgroup (Multiplicative ℤ)) ⊤) (Ω : Set (Multiplicative ℤ)),
      IsBernsteinComponent U.1 Ω := by
  let U : Subgroup (Multiplicative ℤ) := Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ))
  have hbot : U ≠ ⊥ := fun h ↦ by
    have hm : Multiplicative.ofAdd (2 : ℤ) ∈ (⊥ : Subgroup (Multiplicative ℤ)) :=
      h ▸ Subgroup.mem_zpowers (Multiplicative.ofAdd (2 : ℤ))
    simpa using congrArg Multiplicative.toAdd (Subgroup.mem_bot.mp hm)
  have htop : U ≠ ⊤ := fun h ↦ by
    rcases Subgroup.mem_zpowers_iff.mp (h.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ℤ)))
      with ⟨k, hk⟩
    have he := congrArg Multiplicative.toAdd hk; simp at he; omega
  exact ⟨⟨U, bot_lt_iff_ne_bot.mpr hbot, lt_top_iff_ne_top.mpr htop⟩, MulAction.orbit U 1, 1, rfl⟩

/-- Negative non-tautology witness for `AutomorphicForm.IsBernsteinComponent` on `Multiplicative`
over $\mathbb{Z}$: the empty set is not a Bernstein component. -/
theorem exists_not_isBernsteinComponent :
    ∃ (U : Subgroup (Multiplicative ℤ)) (Ω : Set (Multiplicative ℤ)),
      ¬ IsBernsteinComponent U Ω :=
  ⟨Subgroup.zpowers (Multiplicative.ofAdd (2 : ℤ)), ∅,
    fun ⟨π₀, h⟩ ↦ Set.notMem_empty π₀ (h ▸ MulAction.mem_orbit_self π₀)⟩

/-- For a commutative group $G$ acting on $X$ and $m \in \mathbb{N}$, a central-character map
$\omega : X \to G$ is $m$-equivariant if $\omega(g \cdot \pi) = g^m \omega(\pi)$ for all $g \in G$
and $\pi \in X$. -/
def IsCentralCharEquivariant {G X : Type*} [CommGroup G] [MulAction G X] (m : ℕ) (ω : X → G) :
    Prop :=
  ∀ (g : G) (π : X), ω (g • π) = g ^ m * ω π

/-- Characterization of `AutomorphicForm.IsCentralCharEquivariant`. -/
@[simp, grind =]
lemma isCentralCharEquivariant_iff {G X : Type*} [CommGroup G] [MulAction G X] {m : ℕ}
    {ω : X → G} :
    IsCentralCharEquivariant m ω ↔ ∀ (g : G) (π : X), ω (g • π) = g ^ m * ω π := Iff.rfl

/-- If $\omega : X \to G$ is $m$-equivariant under twists by a commutative group $G$, then
$\mathrm{Stab}_G(\pi) \le \ker(g \mapsto g^m)$ for all $\pi \in X$. -/
theorem IsCentralCharEquivariant.stabilizer_le_ker_pow {G X : Type*} [CommGroup G] [MulAction G X]
    {m : ℕ} {ω : X → G} (hω : IsCentralCharEquivariant m ω) (π : X) :
    MulAction.stabilizer G π ≤ (powMonoidHom m : G →* G).ker := fun g hg ↦ by
  rw [MonoidHom.mem_ker, powMonoidHom_apply]
  have heq : ω (g • π) = ω π := congrArg ω (MulAction.mem_stabilizer_iff.mp hg)
  rw [hω g π] at heq
  exact mul_right_cancel (heq.trans (one_mul (ω π)).symm)

/-- Positive non-vacuity witness for `AutomorphicForm.IsCentralCharEquivariant` on `Multiplicative`
over $\mathbb{Z}$ at exponent $m + 2 = 2$ with non-identity squaring map $\omega(x) = x^2$. -/
theorem exists_isCentralCharEquivariant :
    ∃ (m : ℕ) (ω : ({id}ᶜ : Set (Multiplicative ℤ → Multiplicative ℤ))),
      IsCentralCharEquivariant (m + 2) ω.1 := by
  refine ⟨0, ⟨fun x ↦ x ^ 2, fun h ↦ ?_⟩, fun g π ↦ by simp [smul_eq_mul, mul_pow]⟩
  simpa using congrArg Multiplicative.toAdd (congrFun h (Multiplicative.ofAdd (1 : ℤ)))

/-- Negative non-tautology witness for `AutomorphicForm.IsCentralCharEquivariant` on
`Multiplicative` over $\mathbb{Z}$: the squaring map $\omega(x) = x^2$ is not $1$-equivariant. -/
theorem exists_not_isCentralCharEquivariant :
    ∃ ω : ({id}ᶜ : Set (Multiplicative ℤ → Multiplicative ℤ)),
      ¬ IsCentralCharEquivariant 1 ω.1 :=
  ⟨⟨fun x ↦ x ^ 2, fun h ↦ by
      simpa using congrArg Multiplicative.toAdd (congrFun h (Multiplicative.ofAdd (1 : ℤ)))⟩,
    fun h ↦ by simpa using congrArg Multiplicative.toAdd (h (Multiplicative.ofAdd (1 : ℤ)) 1)⟩

end BernsteinComponent

/-! ### 2. Lattice-Supported and Cuspidal Bernstein Subalgebras -/

section CuspidalBernstein

variable {E : Type*} [CommRing E]

variable (E) in
/-- For a commutative ring $E$, an additive group $M$, and an additive subgroup $L \le M$, the
lattice-supported group subalgebra $E[L] \le \mathrm{AddMonoidAlgebra}\,E\,M$ consists of elements
whose nonzero coefficients lie in $L$. -/
noncomputable def laurentSubalgebraOfAddSubgroup {M : Type*} [AddGroup M] (L : AddSubgroup M) :
    Subalgebra E (AddMonoidAlgebra E M) where
  carrier := {f : AddMonoidAlgebra E M | ∀ k : M, f.coeff k ≠ 0 → k ∈ L}
  mul_mem' {f g} hf hg k hk := by
    classical
    rcases Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset f g
      (Finsupp.mem_support_iff.mpr hk)) with ⟨x, hx, y, hy, rfl⟩
    exact L.add_mem (hf x (Finsupp.mem_support_iff.mp hx)) (hg y (Finsupp.mem_support_iff.mp hy))
  one_mem' k hk := by
    classical
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hk
    split_ifs at hk with h0
    · exact h0 ▸ L.zero_mem
    · exact absurd rfl hk
  add_mem' {f g} hf hg k hk := by
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply] at hk
    by_cases hfk : f.coeff k = 0
    · rw [hfk, zero_add] at hk; exact hg k hk
    · exact hf k hfk
  zero_mem' _ hk := absurd rfl hk
  algebraMap_mem' r k hk := by
    classical
    rw [Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def,
      AddMonoidAlgebra.smul_single', mul_one, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at hk
    split_ifs at hk with h0
    · exact h0 ▸ L.zero_mem
    · exact absurd rfl hk

variable (E) in
/-- Carrier formula for `AutomorphicForm.laurentSubalgebraOfAddSubgroup`. -/
lemma laurentSubalgebraOfAddSubgroup_def {M : Type*} [AddGroup M] (L : AddSubgroup M) :
    (laurentSubalgebraOfAddSubgroup E L : Set (AddMonoidAlgebra E M)) =
      {f : AddMonoidAlgebra E M | ∀ k : M, f.coeff k ≠ 0 → k ∈ L} := rfl

/-- Membership criterion for `AutomorphicForm.laurentSubalgebraOfAddSubgroup`. -/
@[simp, grind =]
lemma mem_laurentSubalgebraOfAddSubgroup_iff {M : Type*} [AddGroup M] {L : AddSubgroup M}
    {f : AddMonoidAlgebra E M} :
    f ∈ laurentSubalgebraOfAddSubgroup E L ↔ ∀ k : M, f.coeff k ≠ 0 → k ∈ L := Iff.rfl

variable (E) in
/-- The cuspidal Bernstein subalgebra $E[m_0\mathbb{Z}] \le E[\mathbb{Z}]$ consisting of Laurent
polynomials supported on integer multiples of $m_0 \in \mathbb{N}$. -/
noncomputable def cuspidalBernsteinSubalgebra (m₀ : ℕ) : Subalgebra E (AddMonoidAlgebra E ℤ) :=
  laurentSubalgebraOfAddSubgroup E (AddMonoidHom.range (AddMonoidHom.mulLeft (m₀ : ℤ)))

variable (E) in
/-- Definitional equation for `AutomorphicForm.cuspidalBernsteinSubalgebra`. -/
lemma cuspidalBernsteinSubalgebra_def (m₀ : ℕ) :
    cuspidalBernsteinSubalgebra E m₀ =
      laurentSubalgebraOfAddSubgroup E (AddMonoidHom.range (AddMonoidHom.mulLeft (m₀ : ℤ))) := rfl

/-- Membership criterion for `AutomorphicForm.cuspidalBernsteinSubalgebra`. -/
@[simp, grind =]
lemma mem_cuspidalBernsteinSubalgebra_iff {m₀ : ℕ} {f : AddMonoidAlgebra E ℤ} :
    f ∈ cuspidalBernsteinSubalgebra E m₀ ↔ ∀ k : ℤ, f.coeff k ≠ 0 → (m₀ : ℤ) ∣ k := by
  simp only [cuspidalBernsteinSubalgebra, mem_laurentSubalgebraOfAddSubgroup_iff,
    AddMonoidHom.mem_range, AddMonoidHom.coe_mulLeft]
  exact forall₂_congr fun k _ ↦ ⟨fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩, fun ⟨n, hn⟩ ↦ ⟨n, hn.symm⟩⟩

variable (E) in
/-- The $m_0$-power $E$-algebra endomorphism of $\mathrm{AddMonoidAlgebra}\,E\,\mathbb{Z}$ sending
$[n] \mapsto [m_0 n]$. -/
noncomputable def cuspidalBernsteinHom (m₀ : ℕ) :
    AddMonoidAlgebra E ℤ →ₐ[E] AddMonoidAlgebra E ℤ :=
  AddMonoidAlgebra.mapDomainAlgHom E E (AddMonoidHom.mulLeft (m₀ : ℤ))

variable (E) in
/-- Definitional equation for `AutomorphicForm.cuspidalBernsteinHom`. -/
lemma cuspidalBernsteinHom_def (m₀ : ℕ) :
    cuspidalBernsteinHom E m₀ =
      AddMonoidAlgebra.mapDomainAlgHom E E (AddMonoidHom.mulLeft (m₀ : ℤ)) := rfl

/-- The range of `AutomorphicForm.cuspidalBernsteinHom` equals
`AutomorphicForm.cuspidalBernsteinSubalgebra`. -/
@[simp, grind =]
theorem range_cuspidalBernsteinHom (m₀ : ℕ) :
    (cuspidalBernsteinHom E m₀).range = cuspidalBernsteinSubalgebra E m₀ := by
  ext f
  constructor
  · rw [AlgHom.mem_range]
    rintro ⟨g, rfl⟩
    rw [← g.sum_coeff_single, Finsupp.sum, map_sum]
    refine Subalgebra.sum_mem (cuspidalBernsteinSubalgebra E m₀) fun n _ ↦ ?_
    have hsingle : cuspidalBernsteinHom E m₀ (AddMonoidAlgebra.single n (g.coeff n)) =
        AddMonoidAlgebra.single ((m₀ : ℤ) * n) (g.coeff n) := by
      rw [cuspidalBernsteinHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidHom.coe_mulLeft]
    rw [hsingle, mem_cuspidalBernsteinSubalgebra_iff]
    intro m hm
    classical
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hm
    split_ifs at hm with hnm
    · exact ⟨n, hnm.symm⟩
    · exact absurd rfl hm
  · intro hf
    rw [← f.sum_coeff_single, Finsupp.sum]
    refine Subalgebra.sum_mem (cuspidalBernsteinHom E m₀).range fun k hk ↦ ?_
    rcases mem_cuspidalBernsteinSubalgebra_iff.mp hf k (Finsupp.mem_support_iff.mp hk) with
      ⟨n, rfl⟩
    rw [AlgHom.mem_range]
    exact ⟨AddMonoidAlgebra.single n (f.coeff ((m₀ : ℤ) * n)), by
      rw [cuspidalBernsteinHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
        AddMonoidAlgebra.mapDomain_single, AddMonoidHom.coe_mulLeft]⟩

/-- When $m_0 \neq 0$, `AutomorphicForm.cuspidalBernsteinHom` is injective. -/
theorem cuspidalBernsteinHom_injective {m₀ : ℕ} (hm₀ : m₀ ≠ 0) :
    Function.Injective (cuspidalBernsteinHom E m₀) := fun _ _ hfg ↦
  AddMonoidAlgebra.ext (Finsupp.mapDomain_injective
    (mul_right_injective₀ (Nat.cast_ne_zero.mpr hm₀)) (congrArg AddMonoidAlgebra.coeff hfg))

variable (E) in
/-- For $m_0 \neq 0$, the canonical $E$-algebra isomorphism
$\mathrm{AddMonoidAlgebra}\,E\,\mathbb{Z} \simeq_E E[m_0\mathbb{Z}]$ induced by $T \mapsto T^{m_0}$.
-/
noncomputable def cuspidalBernsteinAlgEquiv {m₀ : ℕ} (hm₀ : m₀ ≠ 0) :
    AddMonoidAlgebra E ℤ ≃ₐ[E] cuspidalBernsteinSubalgebra E m₀ :=
  (AlgEquiv.ofInjective (cuspidalBernsteinHom E m₀)
    (cuspidalBernsteinHom_injective hm₀)).trans
    (Subalgebra.equivOfEq _ _ (range_cuspidalBernsteinHom m₀))

variable (E) in
/-- Definitional equation for `AutomorphicForm.cuspidalBernsteinAlgEquiv`. -/
lemma cuspidalBernsteinAlgEquiv_def {m₀ : ℕ} (hm₀ : m₀ ≠ 0) :
    cuspidalBernsteinAlgEquiv E hm₀ =
      (AlgEquiv.ofInjective (cuspidalBernsteinHom E m₀)
        (cuspidalBernsteinHom_injective hm₀)).trans
        (Subalgebra.equivOfEq _ _ (range_cuspidalBernsteinHom m₀)) := rfl

/-- Underlying Laurent polynomial of `AutomorphicForm.cuspidalBernsteinAlgEquiv E hm₀ f`. -/
@[simp, grind =]
lemma cuspidalBernsteinAlgEquiv_apply {m₀ : ℕ} (hm₀ : m₀ ≠ 0) (f : AddMonoidAlgebra E ℤ) :
    (cuspidalBernsteinAlgEquiv E hm₀ f : AddMonoidAlgebra E ℤ) = cuspidalBernsteinHom E m₀ f := rfl

/-- Inverse evaluation of `AutomorphicForm.cuspidalBernsteinAlgEquiv` on the image of
`AutomorphicForm.cuspidalBernsteinHom`. -/
@[simp, grind =]
lemma cuspidalBernsteinAlgEquiv_symm_apply {m₀ : ℕ} (hm₀ : m₀ ≠ 0) (f : AddMonoidAlgebra E ℤ)
    (hf : cuspidalBernsteinHom E m₀ f ∈ cuspidalBernsteinSubalgebra E m₀) :
    (cuspidalBernsteinAlgEquiv E hm₀).symm ⟨cuspidalBernsteinHom E m₀ f, hf⟩ = f :=
  (cuspidalBernsteinAlgEquiv E hm₀).symm_apply_eq.mpr rfl

/-- The $n$-th coefficient of `(cuspidalBernsteinAlgEquiv E hm₀).symm g` equals the $(m_0 n)$-th
coefficient of $g$. -/
@[simp, grind =]
theorem coeff_cuspidalBernsteinAlgEquiv_symm {m₀ : ℕ} (hm₀ : m₀ ≠ 0)
    (g : cuspidalBernsteinSubalgebra E m₀) (n : ℤ) :
    ((cuspidalBernsteinAlgEquiv E hm₀).symm g).coeff n =
      (g : AddMonoidAlgebra E ℤ).coeff ((m₀ : ℤ) * n) := by
  have hinj : Function.Injective (AddMonoidHom.mulLeft (m₀ : ℤ)) :=
    mul_right_injective₀ (Nat.cast_ne_zero.mpr hm₀)
  set f := (cuspidalBernsteinAlgEquiv E hm₀).symm g
  have hfg : (cuspidalBernsteinHom E m₀ f).coeff ((m₀ : ℤ) * n) =
      (g : AddMonoidAlgebra E ℤ).coeff ((m₀ : ℤ) * n) :=
    congrArg (fun x : AddMonoidAlgebra E ℤ ↦ x.coeff ((m₀ : ℤ) * n))
      (congrArg Subtype.val ((cuspidalBernsteinAlgEquiv E hm₀).apply_symm_apply g))
  rw [← hfg, cuspidalBernsteinHom, AddMonoidAlgebra.mapDomainAlgHom_apply,
    AddMonoidAlgebra.coeff_mapDomain]
  exact (Finsupp.mapDomain_apply' Set.univ f.coeff (Set.subset_univ _)
    hinj.injOn (Set.mem_univ n)).symm

/-- Diagonal scaling $E$-algebra endomorphism of $\mathrm{AddMonoidAlgebra}\,E\,\mathbb{Z}$ sending
$[k] \mapsto \zeta^k [k]$ for $\zeta \in E^\times$. -/
noncomputable def laurentScaleEnd (ζ : Eˣ) :
    AddMonoidAlgebra E ℤ →ₐ[E] AddMonoidAlgebra E ℤ :=
  AddMonoidAlgebra.lift E (AddMonoidAlgebra E ℤ) ℤ
    { toFun := fun k ↦ AddMonoidAlgebra.single k.toAdd ((ζ ^ k.toAdd : Eˣ) : E)
      map_one' := by rw [toAdd_one, zpow_zero, Units.val_one]; rfl
      map_mul' := fun x y ↦ by
        rw [toAdd_mul, zpow_add, Units.val_mul, ← AddMonoidAlgebra.single_mul_single] }

/-- Definitional equation for `AutomorphicForm.laurentScaleEnd`. -/
lemma laurentScaleEnd_def (ζ : Eˣ) :
    laurentScaleEnd ζ =
      AddMonoidAlgebra.lift E (AddMonoidAlgebra E ℤ) ℤ
        { toFun := fun k ↦ AddMonoidAlgebra.single k.toAdd ((ζ ^ k.toAdd : Eˣ) : E)
          map_one' := by rw [toAdd_one, zpow_zero, Units.val_one]; rfl
          map_mul' := fun x y ↦ by
            rw [toAdd_mul, zpow_add, Units.val_mul, ← AddMonoidAlgebra.single_mul_single] } := rfl

/-- The $k$-th coefficient of `AutomorphicForm.laurentScaleEnd ζ f` is $f_k \cdot \zeta^k$. -/
@[simp, grind =]
lemma coeff_laurentScaleEnd (ζ : Eˣ) (f : AddMonoidAlgebra E ℤ) (k : ℤ) :
    (laurentScaleEnd ζ f).coeff k = f.coeff k * ((ζ ^ k : Eˣ) : E) := by
  have hsingle : ∀ (m : ℤ) (c : E), laurentScaleEnd ζ (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single m (c * ((ζ ^ m : Eˣ) : E)) := fun m c ↦ by
    rw [laurentScaleEnd, AddMonoidAlgebra.lift_single, MonoidHom.coe_mk, OneHom.coe_mk,
      toAdd_ofAdd]
    exact AddMonoidAlgebra.smul_single' c m ((ζ ^ m : Eˣ) : E)
  induction f using AddMonoidAlgebra.induction_on with
  | of m =>
    classical
    rw [AddMonoidAlgebra.of_apply, hsingle, AddMonoidAlgebra.coeff_single,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with hmk
    · exact hmk ▸ rfl
    · rw [zero_mul]
  | add f g hf hg =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, hf, hg, add_mul]
  | smul r f hf =>
    rw [AlgHom.map_smul_of_tower, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_smul,
      Finsupp.smul_apply, Finsupp.smul_apply, hf, smul_mul_assoc]

/-- Every $f \in E[m_0\mathbb{Z}]$ is fixed by `AutomorphicForm.laurentScaleEnd` at any $m_0$-th
root of unity $\zeta \in \mu_{m_0}(E)$. -/
theorem laurentScaleEnd_eq_self_of_mem_rootsOfUnity {m₀ : ℕ} {ζ : Eˣ}
    (hζ : ζ ∈ rootsOfUnity m₀ E) {f : AddMonoidAlgebra E ℤ}
    (hf : f ∈ cuspidalBernsteinSubalgebra E m₀) :
    laurentScaleEnd ζ f = f := by
  ext k
  rw [coeff_laurentScaleEnd]
  by_cases hfk : f.coeff k = 0
  · rw [hfk, zero_mul]
  · rcases mem_cuspidalBernsteinSubalgebra_iff.mp hf k hfk with ⟨q, rfl⟩
    have hζ1 : ζ ^ (m₀ : ℤ) = 1 := by rw [zpow_natCast]; exact (mem_rootsOfUnity m₀ ζ).mp hζ
    rw [zpow_mul, hζ1, one_zpow, Units.val_one, mul_one]

/-- Over an integral domain $E$, if $\zeta \in E^\times$ is a primitive $m_0$-th root of unity,
then $f \in E[m_0\mathbb{Z}]$ if and only if $f(\zeta T) = f(T)$. -/
theorem mem_cuspidalBernsteinSubalgebra_iff_laurentScaleEnd_eq_self [IsDomain E] {m₀ : ℕ}
    {ζ : Eˣ} (hζ : IsPrimitiveRoot (ζ : E) m₀) (f : AddMonoidAlgebra E ℤ) :
    f ∈ cuspidalBernsteinSubalgebra E m₀ ↔ laurentScaleEnd ζ f = f := by
  have hζu : IsPrimitiveRoot ζ m₀ := IsPrimitiveRoot.coe_units_iff.mp hζ
  refine ⟨fun hf ↦ laurentScaleEnd_eq_self_of_mem_rootsOfUnity hζu.mem_rootsOfUnity hf,
    fun h ↦ mem_cuspidalBernsteinSubalgebra_iff.mpr fun k hk ↦ ?_⟩
  have hcoeff : (laurentScaleEnd ζ f).coeff k = f.coeff k * 1 := by rw [h, mul_one]
  rw [coeff_laurentScaleEnd] at hcoeff
  exact (hζu.zpow_eq_one_iff_dvd k).mp (Units.ext (mul_left_cancel₀ hk hcoeff))

end CuspidalBernstein

/-! ### 3. Jacquet–Emerton Fiber Adjunction and Ideal-Power Torsion -/

section IdealPowerTorsion

variable {R J : Type*} [CommRing R] [AddCommMonoid J] [Module R J]

/-- Every $I$-torsion element of $J$ lies in the $I^\infty$-torsion submodule
`Ideal.primaryComponent` $J$ $I$. -/
theorem torsionBySet_le_primaryComponent (I : Ideal R) :
    Submodule.torsionBySet R J I ≤ I.primaryComponent J := fun _ hx ↦
  (I.primaryComponent_mem J _).mpr ⟨1, by simpa only [pow_one] using hx⟩

end IdealPowerTorsion

section JacquetEmertonFiber

open TensorProduct

variable {E R V J : Type*} [CommRing E] [CommRing R] [Algebra E R]
  [AddCommGroup V] [Module E V] [AddCommGroup J] [Module E J] [Module R J] [IsScalarTower E R J]

variable (E R V J) in
/-- Jacquet–Emerton fiber $E$-linear isomorphism
$\mathrm{Hom}_R((R/\mathfrak{m}) \otimes_E V, J) \simeq_E \mathrm{Hom}_E(V, J[\mathfrak{m}])$
induced by evaluation at $\overline{1} \otimes_E v$. -/
noncomputable def jacquetEmertonFiberEquiv (𝔪 : Ideal R) :
    (((R ⧸ 𝔪) ⊗[E] V) →ₗ[R] J) ≃ₗ[E] (V →ₗ[E] Submodule.torsionBySet R J 𝔪) :=
  (((TensorProduct.AlgebraTensorModule.lift.equiv E R R (R ⧸ 𝔪) V J).symm.trans
    (𝔪.quotientLinearMapEquivTorsionBySet (V →ₗ[E] J))).restrictScalars E).trans
    { toFun := fun x ↦
        { toFun := fun v ↦ ⟨x.1 v, by
            rw [Submodule.mem_torsionBySet_iff]
            intro a
            have hx := x.2
            rw [Submodule.mem_torsionBySet_iff] at hx
            exact congrArg (fun g : V →ₗ[E] J ↦ g v) (hx a)⟩
          map_add' := fun v₁ v₂ ↦ by ext; exact map_add x.1 v₁ v₂
          map_smul' := fun c v ↦ by ext; exact map_smul x.1 c v }
      invFun := fun g ↦ ⟨(Submodule.subtype _).restrictScalars E ∘ₗ g, by
        rw [Submodule.mem_torsionBySet_iff]
        intro a; ext v
        have hgv := (g v).2
        rw [Submodule.mem_torsionBySet_iff] at hgv
        exact hgv a⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

/-- Forward evaluation formula for `AutomorphicForm.jacquetEmertonFiberEquiv`. -/
@[simp, grind =]
lemma jacquetEmertonFiberEquiv_apply (𝔪 : Ideal R) (f : ((R ⧸ 𝔪) ⊗[E] V) →ₗ[R] J) (v : V) :
    (jacquetEmertonFiberEquiv E R V J 𝔪 f v : J) = f (1 ⊗ₜ[E] v) := by
  change ((𝔪.quotientLinearMapEquivTorsionBySet (V →ₗ[E] J)
    ((TensorProduct.AlgebraTensorModule.lift.equiv E R R (R ⧸ 𝔪) V J).symm f) : V →ₗ[E] J) v) =
      f (1 ⊗ₜ[E] v)
  rw [Ideal.coe_quotientLinearMapEquivTorsionBySet_apply]
  rfl

/-- Inverse evaluation formula for `AutomorphicForm.jacquetEmertonFiberEquiv`. -/
@[simp, grind =]
lemma jacquetEmertonFiberEquiv_symm_apply (𝔪 : Ideal R)
    (g : V →ₗ[E] Submodule.torsionBySet R J 𝔪) (r : R) (v : V) :
    (jacquetEmertonFiberEquiv E R V J 𝔪).symm g (Ideal.Quotient.mk 𝔪 r ⊗ₜ[E] v) =
      r • (g v : J) := by
  change ((𝔪.quotientLinearMapEquivTorsionBySet (V →ₗ[E] J)).symm
      ⟨(Submodule.subtype _).restrictScalars E ∘ₗ g, _⟩ (Ideal.Quotient.mk 𝔪 r)) v = r • (g v : J)
  rw [Ideal.quotientLinearMapEquivTorsionBySet_symm_apply_mk]
  rfl

end JacquetEmertonFiber

/-! ### 4. Fredholm Polynomials and Unit Invertibility of Roots -/

section FredholmPolynomial

open Polynomial

/-- A polynomial $P \in S[X]$ over a semiring $S$ is a Fredholm polynomial if its evaluation at $0$
is a unit in $S^\times$. -/
def IsFredholmPolynomial {S : Type*} [Semiring S] (P : S[X]) : Prop :=
  IsUnit (P.eval 0)

/-- Characterization of `AutomorphicForm.IsFredholmPolynomial` as `IsUnit (P.eval 0)`. -/
@[simp, grind =]
lemma isFredholmPolynomial_iff {S : Type*} [Semiring S] {P : S[X]} :
    IsFredholmPolynomial P ↔ IsUnit (P.eval 0) := Iff.rfl

/-- Equivalent characterization of `AutomorphicForm.IsFredholmPolynomial` via the constant
coefficient `P.coeff 0`. -/
theorem isFredholmPolynomial_iff_isUnit_coeff_zero {S : Type*} [Semiring S] {P : S[X]} :
    IsFredholmPolynomial P ↔ IsUnit (P.coeff 0) := by
  rw [isFredholmPolynomial_iff, ← coeff_zero_eq_eval_zero]

/-- The constant polynomial $1 \in S[X]$ is a Fredholm polynomial. -/
theorem isFredholmPolynomial_one {S : Type*} [Semiring S] : IsFredholmPolynomial (1 : S[X]) := by
  simp [isFredholmPolynomial_iff]

/-- A constant polynomial $C(r) \in S[X]$ is a Fredholm polynomial if and only if $r \in S^\times$.
-/
@[grind =]
theorem isFredholmPolynomial_C_iff {S : Type*} [Semiring S] {r : S} :
    IsFredholmPolynomial (C r) ↔ IsUnit r := by simp [isFredholmPolynomial_iff]

/-- The product of two Fredholm polynomials over a semiring $S$ is a Fredholm polynomial. -/
theorem IsFredholmPolynomial.mul {S : Type*} [Semiring S] {P Q : S[X]}
    (hP : IsFredholmPolynomial P) (hQ : IsFredholmPolynomial Q) :
    IsFredholmPolynomial (P * Q) := by
  rw [isFredholmPolynomial_iff_isUnit_coeff_zero, coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]
  exact (isFredholmPolynomial_iff_isUnit_coeff_zero.mp hP).mul
    (isFredholmPolynomial_iff_isUnit_coeff_zero.mp hQ)

/-- Any natural power of a Fredholm polynomial over a semiring $S$ is a Fredholm polynomial. -/
theorem IsFredholmPolynomial.pow {S : Type*} [Semiring S] {P : S[X]}
    (hP : IsFredholmPolynomial P) (n : ℕ) : IsFredholmPolynomial (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isFredholmPolynomial_one
  | succ _ ih => rw [pow_succ]; exact ih.mul hP

/-- A finite product of Fredholm polynomials over a commutative semiring $R$ is a Fredholm
polynomial. -/
theorem IsFredholmPolynomial.prod {ι R : Type*} [CommSemiring R] {s : Finset ι} {f : ι → R[X]}
    (hf : ∀ i ∈ s, IsFredholmPolynomial (f i)) : IsFredholmPolynomial (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact isFredholmPolynomial_one
  | @insert a s has ih =>
    rw [Finset.prod_insert has]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Over a ring $R$, every linear factor $1 - c X \in R[X]$ is a Fredholm polynomial. -/
theorem isFredholmPolynomial_one_sub_C_mul_X {R : Type*} [Ring R] (c : R) :
    IsFredholmPolynomial (1 - C c * X) := by simp [isFredholmPolynomial_iff]

/-- Positive non-vacuity witness for `AutomorphicForm.IsFredholmPolynomial` on $\mathbb{Z}[X]$:
$1 - X$ is a Fredholm polynomial. -/
theorem exists_isFredholmPolynomial :
    ∃ (u : ℤˣ) (Q : ℤ[X]), IsFredholmPolynomial (1 + X * (C (u : ℤ) + X * Q)) :=
  ⟨-1, 0, by simp [isFredholmPolynomial_iff]⟩

/-- Negative non-tautology witness for `AutomorphicForm.IsFredholmPolynomial` on $\mathbb{Z}[X]$:
$X$ is not a Fredholm polynomial. -/
theorem exists_not_isFredholmPolynomial : ∃ P : ℤ[X], ¬ IsFredholmPolynomial P :=
  ⟨X, by simp [isFredholmPolynomial_iff]⟩

/-- For a finite index set $s$ and scalars $c : \iota \to R$ in a commutative ring $R$, the finite
Fredholm polynomial product is $F_{s, c}(X) := \prod_{i \in s}(1 - c_i X) \in R[X]$. -/
noncomputable def fredholmPolyProd {ι R : Type*} [CommRing R] (s : Finset ι) (c : ι → R) : R[X] :=
  ∏ i ∈ s, (1 - C (c i) * X)

/-- Definitional equation for `AutomorphicForm.fredholmPolyProd`. -/
lemma fredholmPolyProd_def {ι R : Type*} [CommRing R] (s : Finset ι) (c : ι → R) :
    fredholmPolyProd s c = ∏ i ∈ s, (1 - C (c i) * X) := rfl

/-- The empty Fredholm polynomial product equals $1$. -/
@[simp, grind =]
lemma fredholmPolyProd_empty {ι R : Type*} [CommRing R] (c : ι → R) :
    fredholmPolyProd (∅ : Finset ι) c = 1 := Finset.prod_empty

/-- Inserting $a \notin s$ multiplies `AutomorphicForm.fredholmPolyProd` by $1 - c_a X$. -/
theorem fredholmPolyProd_insert {ι R : Type*} [DecidableEq ι] [CommRing R] {a : ι} {s : Finset ι}
    (has : a ∉ s) (c : ι → R) :
    fredholmPolyProd (insert a s) c = (1 - C (c a) * X) * fredholmPolyProd s c :=
  Finset.prod_insert has

/-- Every finite Fredholm polynomial product $F_{s, c}(X)$ is a Fredholm polynomial. -/
theorem isFredholmPolynomial_fredholmPolyProd {ι R : Type*} [CommRing R] (s : Finset ι)
    (c : ι → R) : IsFredholmPolynomial (fredholmPolyProd s c) :=
  IsFredholmPolynomial.prod fun i _ ↦ isFredholmPolynomial_one_sub_C_mul_X (c i)

/-- Pointwise evaluation of `AutomorphicForm.fredholmPolyProd` at $x \in R$ equals
$\prod_{i \in s}(1 - c_i x)$. -/
theorem eval_fredholmPolyProd {ι R : Type*} [CommRing R] (s : Finset ι) (c : ι → R) (x : R) :
    (fredholmPolyProd s c).eval x = ∏ i ∈ s, (1 - c i * x) := by
  rw [fredholmPolyProd, Polynomial.eval_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

/-- Algebra evaluation of `AutomorphicForm.fredholmPolyProd` at $a \in A$ equals
$\prod_{i \in s}(1 - c_i \cdot a)$. -/
theorem aeval_fredholmPolyProd {ι R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (s : Finset ι) (c : ι → R) (a : A) :
    aeval a (fredholmPolyProd s c) = ∏ i ∈ s, (1 - algebraMap R A (c i) * a) := by
  rw [fredholmPolyProd, map_prod]
  exact Finset.prod_congr rfl fun _ _ ↦ by simp

private lemma aeval_divX_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {P : R[X]} (hP : IsFredholmPolynomial P) {a : A} (ha : aeval a P = 0) :
    a * aeval a P.divX + algebraMap R A (↑hP.unit : R) = 0 := by
  have h := congrArg (aeval a) (X_mul_divX_add P)
  rwa [map_add, map_mul, aeval_X, aeval_C, coeff_zero_eq_eval_zero, ← IsUnit.unit_spec hP, ha] at h

/-- Explicit unit in $A^\times$ constructed from a root $a \in A$ ($\mathrm{aeval}_a(P) = 0$) of a
Fredholm polynomial $P \in R[X]$ over a commutative $R$-algebra $A$, with explicit inverse
$-u^{-1} \cdot \mathrm{aeval}_a(P.\mathrm{divX})$ where $u = P(0) \in R^\times$. -/
noncomputable def IsFredholmPolynomial.unitOfAevalEqZero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {P : R[X]} (hP : IsFredholmPolynomial P) {a : A} (ha : aeval a P = 0) : Aˣ where
  val := a
  inv := -(↑hP.unit⁻¹ : R) • aeval a P.divX
  val_inv := by
    rw [neg_smul, Algebra.smul_def]
    have h1 : algebraMap R A (↑hP.unit : R) * algebraMap R A (↑hP.unit⁻¹ : R) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    linear_combination -algebraMap R A (↑hP.unit⁻¹ : R) * aeval_divX_eq hP ha + h1
  inv_val := by
    rw [neg_smul, Algebra.smul_def]
    have h1 : algebraMap R A (↑hP.unit⁻¹ : R) * algebraMap R A (↑hP.unit : R) = 1 := by
      rw [← map_mul, Units.inv_mul, map_one]
    linear_combination -algebraMap R A (↑hP.unit⁻¹ : R) * aeval_divX_eq hP ha + h1

/-- Underlying value of `IsFredholmPolynomial.unitOfAevalEqZero`. -/
@[simp, grind =]
lemma IsFredholmPolynomial.val_unitOfAevalEqZero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {P : R[X]} (hP : IsFredholmPolynomial P) {a : A} (ha : aeval a P = 0) :
    ((hP.unitOfAevalEqZero ha : Aˣ) : A) = a := rfl

/-- Underlying inverse value of `IsFredholmPolynomial.unitOfAevalEqZero`. -/
@[simp, grind =]
lemma IsFredholmPolynomial.val_inv_unitOfAevalEqZero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {P : R[X]} (hP : IsFredholmPolynomial P) {a : A} (ha : aeval a P = 0) :
    (((hP.unitOfAevalEqZero ha)⁻¹ : Aˣ) : A) = -(↑hP.unit⁻¹ : R) • aeval a P.divX := rfl

/-- Given any explicit unit $u \in R^\times$ satisfying $u = P(0)$, the inverse of
`AutomorphicForm.IsFredholmPolynomial.unitOfAevalEqZero` equals
$-u^{-1} \cdot \mathrm{aeval}_a(P.\mathrm{divX})$. -/
theorem IsFredholmPolynomial.val_inv_unitOfAevalEqZero_of_eq {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {P : R[X]} (hP : IsFredholmPolynomial P) {a : A} (ha : aeval a P = 0)
    {u : Rˣ} (hu : (u : R) = P.eval 0) :
    (((hP.unitOfAevalEqZero ha)⁻¹ : Aˣ) : A) = -(↑u⁻¹ : R) • aeval a P.divX := by
  have hu_eq : hP.unit = u := Units.ext ((IsUnit.unit_spec hP).trans hu.symm)
  rw [val_inv_unitOfAevalEqZero, hu_eq]

/-- Every root $a \in A$ of a Fredholm polynomial $P \in R[X]$ in a commutative $R$-algebra $A$ is
a unit in $A$. -/
theorem IsFredholmPolynomial.isUnit_of_aeval_eq_zero {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {P : R[X]} (hP : IsFredholmPolynomial P) {a : A} (ha : aeval a P = 0) :
    IsUnit a :=
  ⟨hP.unitOfAevalEqZero ha, rfl⟩

/-- Canonical unit in $(R[X]/(P))^\times$ lifting `AdjoinRoot.root` for a Fredholm polynomial
$P \in R[X]$. -/
noncomputable def IsFredholmPolynomial.rootUnit {R : Type*} [CommRing R] {P : R[X]}
    (hP : IsFredholmPolynomial P) : (AdjoinRoot P)ˣ :=
  hP.unitOfAevalEqZero ((AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self)

/-- Definitional equation for `IsFredholmPolynomial.rootUnit`. -/
lemma IsFredholmPolynomial.rootUnit_def {R : Type*} [CommRing R] {P : R[X]}
    (hP : IsFredholmPolynomial P) :
    hP.rootUnit = hP.unitOfAevalEqZero ((AdjoinRoot.aeval_eq P).trans AdjoinRoot.mk_self) := rfl

/-- Underlying value of `IsFredholmPolynomial.rootUnit`. -/
@[simp, grind =]
lemma IsFredholmPolynomial.val_rootUnit {R : Type*} [CommRing R] {P : R[X]}
    (hP : IsFredholmPolynomial P) :
    ((hP.rootUnit : (AdjoinRoot P)ˣ) : AdjoinRoot P) = AdjoinRoot.root P := rfl

/-- Underlying inverse value of `IsFredholmPolynomial.rootUnit`. -/
@[simp, grind =]
lemma IsFredholmPolynomial.val_inv_rootUnit {R : Type*} [CommRing R] {P : R[X]}
    (hP : IsFredholmPolynomial P) :
    (((hP.rootUnit)⁻¹ : (AdjoinRoot P)ˣ) : AdjoinRoot P) =
      -(↑hP.unit⁻¹ : R) • aeval (AdjoinRoot.root P) P.divX := rfl

/-- Every root $a \in A$ of `AutomorphicForm.fredholmPolyProd` in a commutative $R$-algebra $A$ is
a unit in $A$. -/
theorem isUnit_of_aeval_fredholmPolyProd_eq_zero {ι R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {s : Finset ι} {c : ι → R} {a : A} (ha : aeval a (fredholmPolyProd s c) = 0) :
    IsUnit a :=
  (isFredholmPolynomial_fredholmPolyProd s c).isUnit_of_aeval_eq_zero ha

end FredholmPolynomial

end AutomorphicForm
