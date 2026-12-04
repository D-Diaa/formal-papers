module

public import TauCeti.GroupTheory.Abelianization.Conjugation

/-!
# Multiplicative Action Displacements and Abelianized Coinvariants

Given a multiplicative distributive action of a monoid `Q` on a group `M`, this module constructs
the displacement normal subgroup `D(Q, M) ◁ M`, the coinvariant commutator subgroup
`K_ab(Q, M) = D(Q, M) ⊔ [M, M] ◁ M`, and the abelianized coinvariant quotient
`M^ab_Q = M ⧸ K_ab(Q, M)`. We establish its universal property with respect to `Q`-invariant
homomorphisms into commutative groups, its functoriality along equivariant homomorphisms, the
induced `Q`-action on `Abelianization M` together with the canonical isomorphism
`(M^ab)_Q ≃* M^ab_Q`, its collapse to `Abelianization M` under a trivial action, and the
identification `(N^ab)_{G ⧸ N} ≃* N ⧸ (⁅⊤, N⁆.subgroupOf N)` for the conjugation action on the
abelianization of a normal subgroup `N ◁ G`.

## Main declarations

- `MulDistribMulAction.displacementSet`, `MulDistribMulAction.displacementSubgroup`,
  `MulDistribMulAction.coinvariantKer`, `MulDistribMulAction.AbelianizedCoinvariants`,
  `MulDistribMulAction.AbelianizedCoinvariants.mk`: action displacements, coinvariant commutator
  subgroup, and abelianized coinvariant quotient `M^ab_Q`.
- `MulDistribMulAction.AbelianizedCoinvariants.desc`,
  `MulDistribMulAction.AbelianizedCoinvariants.lift`,
  `MulDistribMulAction.AbelianizedCoinvariants.map`,
  `MulDistribMulAction.AbelianizedCoinvariants.congr`,
  `MulDistribMulAction.AbelianizedCoinvariants.mulEquivAbelianizationOfTrivial`: universal property,
  functoriality, and trivial-action collapse.
- `Abelianization.instMulDistribMulAction`, `Abelianization.smul_of`,
  `Abelianization.coinvariantsMulEquiv`, `Abelianization.conjCoinvariantsMulEquiv`: induced
  `Q`-action on `Abelianization M`, canonical isomorphism `(M^ab)_Q ≃* M^ab_Q`, and conjugation
  coinvariant isomorphism `(N^ab)_{G ⧸ N} ≃* N ⧸ (⁅⊤, N⁆.subgroupOf N)`.
-/

public section

open scoped commutatorElement

/-! ### 1. Multiplicative action displacements and abelianized coinvariants -/

namespace MulDistribMulAction

section Defs

variable (Q M : Type*) [Monoid Q] [Group M] [MulDistribMulAction Q M]

/-- The set of multiplicative action displacements `{(q • m) * m⁻¹ | q : Q, m : M}` of a monoid `Q`
acting distributively on a group `M`. -/
@[expose]
def displacementSet : Set M :=
  { x | ∃ (q : Q) (m : M), (q • m) * m⁻¹ = x }

/-- Definitional expansion of `MulDistribMulAction.displacementSet`. -/
theorem displacementSet_def :
    displacementSet Q M = { x | ∃ (q : Q) (m : M), (q • m) * m⁻¹ = x } := by rfl

variable {Q M} in
/-- Membership criterion for `MulDistribMulAction.displacementSet Q M`. -/
@[simp, grind =]
theorem mem_displacementSet_iff {x : M} :
    x ∈ displacementSet Q M ↔ ∃ (q : Q) (m : M), (q • m) * m⁻¹ = x := by rfl

variable {Q M} in
/-- Every displacement `(q • m) * m⁻¹` belongs to `displacementSet Q M`. -/
theorem mul_inv_mem_displacementSet (q : Q) (m : M) : (q • m) * m⁻¹ ∈ displacementSet Q M :=
  ⟨q, m, rfl⟩

variable {Q M} in
/-- The identity element `1 : M` belongs to `displacementSet Q M`. -/
theorem one_mem_displacementSet : (1 : M) ∈ displacementSet Q M := ⟨1, 1, by simp⟩

/-- The displacement normal subgroup `D(Q, M) ◁ M`, defined as the normal closure in `M` of the
action displacement set `{(q • m) * m⁻¹ | q : Q, m : M}`. -/
@[expose]
def displacementSubgroup : Subgroup M :=
  Subgroup.normalClosure (displacementSet Q M)

/-- Definitional expansion of `MulDistribMulAction.displacementSubgroup`. -/
theorem displacementSubgroup_def :
    displacementSubgroup Q M = Subgroup.normalClosure (displacementSet Q M) := by rfl

/-- The displacement subgroup `displacementSubgroup Q M` is normal in `M`. -/
instance instNormalDisplacementSubgroup : (displacementSubgroup Q M).Normal :=
  Subgroup.normalClosure_normal

/-- The generating displacement set is contained in `displacementSubgroup Q M`. -/
theorem subset_displacementSubgroup :
    displacementSet Q M ⊆ (displacementSubgroup Q M : Set M) :=
  Subgroup.subset_normalClosure

variable {Q M} in
/-- Every action displacement `(q • m) * m⁻¹` belongs to `displacementSubgroup Q M`. -/
theorem mul_inv_mem_displacementSubgroup (q : Q) (m : M) :
    (q • m) * m⁻¹ ∈ displacementSubgroup Q M :=
  subset_displacementSubgroup Q M (mul_inv_mem_displacementSet q m)

variable {Q M} in
/-- Every right-handed action displacement `m⁻¹ * (q • m)` belongs to `displacementSubgroup Q M`. -/
theorem inv_mul_smul_mem_displacementSubgroup (q : Q) (m : M) :
    m⁻¹ * (q • m) ∈ displacementSubgroup Q M := by
  have hconj : m⁻¹ * ((q • m) * m⁻¹) * (m⁻¹)⁻¹ ∈ displacementSubgroup Q M :=
    (instNormalDisplacementSubgroup Q M).conj_mem _ (mul_inv_mem_displacementSubgroup q m) m⁻¹
  simpa [mul_assoc] using hconj

variable {Q M} in
/-- A normal subgroup `N ◁ M` contains `displacementSubgroup Q M` if and only if it contains every
displacement `(q • m) * m⁻¹`. -/
theorem displacementSubgroup_le_iff {N : Subgroup M} [N.Normal] :
    displacementSubgroup Q M ≤ N ↔ ∀ (q : Q) (m : M), (q • m) * m⁻¹ ∈ N := by
  rw [displacementSubgroup_def]
  exact ⟨fun h q m ↦ h (Subgroup.subset_normalClosure (mul_inv_mem_displacementSet q m)),
    fun h ↦ Subgroup.normalClosure_le_normal fun _ ⟨q, m, hm⟩ ↦ hm ▸ h q m⟩

/-- When `M` has commutative multiplication, `displacementSubgroup Q M` coincides with the plain
subgroup generated by `displacementSet Q M`. -/
theorem displacementSubgroup_eq_closure [IsMulCommutative M] :
    displacementSubgroup Q M = Subgroup.closure (displacementSet Q M) := by
  let _ : (Subgroup.closure (displacementSet Q M)).Normal :=
    Subgroup.Normal.of_commutator_le M (by rw [commutator_eq_bot]; exact bot_le)
  exact le_antisymm (Subgroup.normalClosure_le_normal Subgroup.subset_closure)
    ((Subgroup.closure_le _).mpr Subgroup.subset_normalClosure)

variable {Q M} in
/-- When `Q` acts trivially on `M`, the displacement subgroup `displacementSubgroup Q M` is `⊥`. -/
theorem displacementSubgroup_eq_bot_of_trivial (htriv : ∀ (q : Q) (m : M), q • m = m) :
    displacementSubgroup Q M = ⊥ := by
  rw [eq_bot_iff, displacementSubgroup_le_iff]
  intro q m
  simp [htriv q m]

/-- The coinvariant commutator subgroup `K_ab(Q, M) := D(Q, M) ⊔ [M, M] ◁ M`, the smallest normal
subgroup of `M` with commutative quotient on which the `Q`-action becomes trivial. -/
@[expose]
def coinvariantKer : Subgroup M :=
  displacementSubgroup Q M ⊔ commutator M

/-- Definitional expansion of `MulDistribMulAction.coinvariantKer`. -/
theorem coinvariantKer_def :
    coinvariantKer Q M = displacementSubgroup Q M ⊔ commutator M := by rfl

/-- The coinvariant commutator subgroup `coinvariantKer Q M` is normal in `M`. -/
instance instNormalCoinvariantKer : (coinvariantKer Q M).Normal :=
  inferInstanceAs ((displacementSubgroup Q M ⊔ commutator M).Normal)

/-- `displacementSubgroup Q M` is contained in `coinvariantKer Q M`. -/
theorem displacementSubgroup_le_coinvariantKer :
    displacementSubgroup Q M ≤ coinvariantKer Q M := le_sup_left

/-- `commutator M` is contained in `coinvariantKer Q M`. -/
theorem commutator_le_coinvariantKer : commutator M ≤ coinvariantKer Q M := le_sup_right

variable {Q M} in
/-- Every action displacement `(q • m) * m⁻¹` belongs to `coinvariantKer Q M`. -/
theorem mul_inv_mem_coinvariantKer (q : Q) (m : M) : (q • m) * m⁻¹ ∈ coinvariantKer Q M :=
  displacementSubgroup_le_coinvariantKer Q M (mul_inv_mem_displacementSubgroup q m)

variable {Q M} in
/-- A normal subgroup `N ◁ M` contains `coinvariantKer Q M` if and only if it contains all action
displacements and `commutator M`. -/
theorem coinvariantKer_le_iff {N : Subgroup M} [N.Normal] :
    coinvariantKer Q M ≤ N ↔ (∀ (q : Q) (m : M), (q • m) * m⁻¹ ∈ N) ∧ commutator M ≤ N := by
  rw [coinvariantKer_def, sup_le_iff, displacementSubgroup_le_iff]

/-- When `M` has commutative multiplication, `coinvariantKer Q M` equals
`displacementSubgroup Q M`. -/
@[simp]
theorem coinvariantKer_eq_displacementSubgroup [IsMulCommutative M] :
    coinvariantKer Q M = displacementSubgroup Q M := by
  rw [coinvariantKer_def, commutator_eq_bot, sup_bot_eq]

/-- When `M` has commutative multiplication, `coinvariantKer Q M` equals the subgroup generated by
`displacementSet Q M`. -/
theorem coinvariantKer_eq_closure [IsMulCommutative M] :
    coinvariantKer Q M = Subgroup.closure (displacementSet Q M) := by
  rw [coinvariantKer_eq_displacementSubgroup, displacementSubgroup_eq_closure]

variable {Q M} in
/-- When `Q` acts trivially on `M`, `coinvariantKer Q M` reduces to `commutator M`. -/
theorem coinvariantKer_eq_commutator_of_trivial (htriv : ∀ (q : Q) (m : M), q • m = m) :
    coinvariantKer Q M = commutator M := by
  rw [coinvariantKer_def, displacementSubgroup_eq_bot_of_trivial htriv, bot_sup_eq]

/-- The quotient `M ⧸ coinvariantKer Q M` has commutative multiplication. -/
instance instIsMulCommutativeQuotientCoinvariantKer :
    IsMulCommutative (M ⧸ coinvariantKer Q M) :=
  Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr (commutator_le_coinvariantKer Q M)

/-- The abelianized coinvariant group `M^ab_Q := M ⧸ coinvariantKer Q M` of a multiplicative
distributive action of a monoid `Q` on a group `M`. -/
@[expose]
def AbelianizedCoinvariants : Type _ :=
  M ⧸ coinvariantKer Q M

end Defs

namespace AbelianizedCoinvariants

section Basic

variable {Q M : Type*} [Monoid Q] [Group M] [MulDistribMulAction Q M]

open scoped IsMulCommutative in
/-- The abelianized coinvariant quotient `AbelianizedCoinvariants Q M` is a commutative group. -/
instance instCommGroup : CommGroup (AbelianizedCoinvariants Q M) :=
  inferInstanceAs (CommGroup (M ⧸ coinvariantKer Q M))

/-- `AbelianizedCoinvariants Q M` is inhabited by `1`. -/
instance instInhabited : Inhabited (AbelianizedCoinvariants Q M) := ⟨1⟩

variable (Q) in
/-- The canonical surjective group homomorphism `M →* AbelianizedCoinvariants Q M`. -/
@[expose]
def mk : M →* AbelianizedCoinvariants Q M :=
  QuotientGroup.mk' (coinvariantKer Q M)

variable (Q) in
/-- Definitional expansion of `AbelianizedCoinvariants.mk`. -/
theorem mk_def :
    (mk Q : M →* AbelianizedCoinvariants Q M) = QuotientGroup.mk' (coinvariantKer Q M) := by rfl

variable (Q) in
/-- The canonical projection `mk Q : M → AbelianizedCoinvariants Q M` is surjective. -/
theorem mk_surjective : Function.Surjective (mk Q : M → AbelianizedCoinvariants Q M) :=
  QuotientGroup.mk'_surjective (coinvariantKer Q M)

variable (Q) in
/-- The kernel of `mk Q : M →* AbelianizedCoinvariants Q M` is `coinvariantKer Q M`. -/
@[simp]
theorem ker_mk : (mk Q : M →* AbelianizedCoinvariants Q M).ker = coinvariantKer Q M :=
  QuotientGroup.ker_mk' (coinvariantKer Q M)

/-- An element `m : M` maps to `1` in `AbelianizedCoinvariants Q M` if and only if
`m ∈ coinvariantKer Q M`. -/
@[simp, grind =]
theorem mk_eq_one_iff {m : M} : mk Q m = 1 ↔ m ∈ coinvariantKer Q M :=
  QuotientGroup.eq_one_iff m

/-- Two elements `m₁, m₂ : M` have equal images in `AbelianizedCoinvariants Q M` if and only if
`m₁⁻¹ * m₂ ∈ coinvariantKer Q M`. -/
theorem mk_eq_mk_iff {m₁ m₂ : M} : mk Q m₁ = mk Q m₂ ↔ m₁⁻¹ * m₂ ∈ coinvariantKer Q M :=
  QuotientGroup.eq

/-- The canonical projection `mk Q` is `Q`-invariant: `mk Q (q • m) = mk Q m`. -/
@[simp, grind =]
theorem mk_smul (q : Q) (m : M) : mk Q (q • m) = mk Q m := by
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, mk_eq_one_iff]
  exact mul_inv_mem_coinvariantKer q m

/-- Quotient induction principle for `AbelianizedCoinvariants Q M`. -/
theorem induction_on {C : AbelianizedCoinvariants Q M → Prop} (x : AbelianizedCoinvariants Q M)
    (h : ∀ m : M, C (mk Q m)) : C x :=
  QuotientGroup.induction_on x h

/-- Two monoid homomorphisms out of `AbelianizedCoinvariants Q M` are equal if they agree after
precomposition with `mk Q`. -/
@[ext (iff := false)]
theorem hom_ext {N : Type*} [Monoid N] {φ ψ : AbelianizedCoinvariants Q M →* N}
    (h : φ.comp (mk Q) = ψ.comp (mk Q)) : φ = ψ :=
  MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun m ↦ DFunLike.congr_fun h m

/-- Two monoid homomorphisms out of `AbelianizedCoinvariants Q M` are equal if and only if their
precompositions with `mk Q` are equal. -/
theorem hom_ext_iff {N : Type*} [Monoid N] {φ ψ : AbelianizedCoinvariants Q M →* N} :
    φ = ψ ↔ φ.comp (mk Q) = ψ.comp (mk Q) :=
  ⟨fun h ↦ h ▸ rfl, hom_ext⟩

/-- Two multiplicative equivalences out of `AbelianizedCoinvariants Q M` are equal if they agree on
all classes `mk Q m`. -/
theorem mulEquiv_ext {N : Type*} [Monoid N] {e e' : AbelianizedCoinvariants Q M ≃* N}
    (h : ∀ m : M, e (mk Q m) = e' (mk Q m)) : e = e' :=
  MulEquiv.toMonoidHom_injective (hom_ext (MonoidHom.ext h))

end Basic

section UniversalProperty

variable {Q M A : Type*} [Monoid Q] [Group M] [MulDistribMulAction Q M]
  [Group A] [IsMulCommutative A]

/-- Every `Q`-invariant group homomorphism `f : M →* A` into a commutative group annihilates
`coinvariantKer Q M`. -/
theorem coinvariantKer_le_ker (f : M →* A) (hf : ∀ (q : Q) (m : M), f (q • m) = f m) :
    coinvariantKer Q M ≤ f.ker := by
  rw [coinvariantKer_le_iff]
  refine ⟨fun q m ↦ ?_, Group.Abelianization.commutator_le_ker f⟩
  rw [MonoidHom.mem_ker, map_mul, map_inv, hf q m, mul_inv_cancel]

/-- Universal descent of a `Q`-invariant group homomorphism `f : M →* A` into a commutative group
across `mk Q : M →* AbelianizedCoinvariants Q M`. -/
@[expose]
def desc (f : M →* A) (hf : ∀ (q : Q) (m : M), f (q • m) = f m) :
    AbelianizedCoinvariants Q M →* A :=
  QuotientGroup.lift (coinvariantKer Q M) f fun _ hx ↦
    MonoidHom.mem_ker.mp (coinvariantKer_le_ker f hf hx)

/-- Definitional expansion of `AbelianizedCoinvariants.desc`. -/
theorem desc_def (f : M →* A) (hf : ∀ (q : Q) (m : M), f (q • m) = f m) :
    desc f hf = QuotientGroup.lift (coinvariantKer Q M) f
      (fun _ hx ↦ MonoidHom.mem_ker.mp (coinvariantKer_le_ker f hf hx)) := by rfl

/-- Evaluating `AbelianizedCoinvariants.desc f hf` on a class `mk Q m` gives `f m`. -/
@[simp, grind =]
theorem desc_mk (f : M →* A) (hf : ∀ (q : Q) (m : M), f (q • m) = f m) (m : M) :
    desc f hf (mk Q m) = f m := by rfl

/-- Composing `AbelianizedCoinvariants.desc f hf` with `mk Q` recovers `f`. -/
@[simp]
theorem desc_comp_mk (f : M →* A) (hf : ∀ (q : Q) (m : M), f (q • m) = f m) :
    (desc f hf).comp (mk Q) = f := MonoidHom.ext fun _ ↦ by rfl

/-- Uniqueness of the universal descent `AbelianizedCoinvariants.desc`. -/
theorem desc_unique (f : M →* A) (hf : ∀ (q : Q) (m : M), f (q • m) = f m)
    {ψ : AbelianizedCoinvariants Q M →* A} (hψ : ∀ m : M, ψ (mk Q m) = f m) :
    ψ = desc f hf :=
  hom_ext (MonoidHom.ext hψ)

/-- Descending the canonical projection `mk Q` along itself yields the identity homomorphism. -/
@[simp]
theorem desc_mk_self :
    desc (mk Q (M := M)) mk_smul = MonoidHom.id (AbelianizedCoinvariants Q M) :=
  hom_ext (by rfl)

variable (Q) in
/-- Universal bijection between `Q`-invariant group homomorphisms `M →* A` into a commutative group
`A` and group homomorphisms `AbelianizedCoinvariants Q M →* A`. -/
def lift :
    { f : M →* A // ∀ (q : Q) (m : M), f (q • m) = f m } ≃
      (AbelianizedCoinvariants Q M →* A) where
  toFun f := desc f.1 f.2
  invFun ψ := ⟨ψ.comp (mk Q), fun q m ↦ by simp⟩
  left_inv _ := Subtype.ext (MonoidHom.ext fun _ ↦ by rfl)
  right_inv _ := hom_ext (MonoidHom.ext fun _ ↦ by rfl)

/-- Definitional expansion of `AbelianizedCoinvariants.lift`. -/
theorem lift_def (f : { f : M →* A // ∀ (q : Q) (m : M), f (q • m) = f m }) :
    lift Q f = desc f.1 f.2 := by rfl

/-- Evaluating `AbelianizedCoinvariants.lift Q f` on a class `mk Q m` gives `f.1 m`. -/
@[simp, grind =]
theorem lift_apply_mk (f : { f : M →* A // ∀ (q : Q) (m : M), f (q • m) = f m }) (m : M) :
    lift Q f (mk Q m) = f.1 m := by rfl

/-- Applying `(AbelianizedCoinvariants.lift Q).symm` to `ψ` returns `ψ.comp (mk Q)`. -/
@[simp, grind =]
theorem coe_lift_symm_apply (ψ : AbelianizedCoinvariants Q M →* A) :
    ((lift Q).symm ψ : M →* A) = ψ.comp (mk Q) := by rfl

end UniversalProperty

section Functoriality

variable (Q : Type*) {M N P : Type*} [Monoid Q] [Group M] [Group N] [Group P]
  [MulDistribMulAction Q M] [MulDistribMulAction Q N] [MulDistribMulAction Q P]

/-- Functorial action on `AbelianizedCoinvariants` induced by a `Q`-equivariant group homomorphism
`f : M →* N`. -/
def map (f : M →* N) (hf : ∀ (q : Q) (m : M), f (q • m) = q • f m) :
    AbelianizedCoinvariants Q M →* AbelianizedCoinvariants Q N :=
  desc ((mk Q).comp f) fun q m ↦ by simp [hf q m]

/-- Definitional expansion of `AbelianizedCoinvariants.map`. -/
theorem map_def (f : M →* N) (hf : ∀ (q : Q) (m : M), f (q • m) = q • f m) :
    map Q f hf = desc ((mk Q).comp f) (fun q m ↦ by simp [hf q m]) := by rfl

variable {Q} in
/-- Evaluating `AbelianizedCoinvariants.map Q f hf` on `mk Q m` gives `mk Q (f m)`. -/
@[simp, grind =]
theorem map_mk (f : M →* N) (hf : ∀ (q : Q) (m : M), f (q • m) = q • f m) (m : M) :
    map Q f hf (mk Q m) = mk Q (f m) := by rfl

/-- Functoriality of `AbelianizedCoinvariants.map` on the identity homomorphism. -/
@[simp]
theorem map_id :
    map Q (MonoidHom.id M) (fun _ _ ↦ rfl) = MonoidHom.id (AbelianizedCoinvariants Q M) :=
  hom_ext (by rfl)

variable {Q} in
/-- Functoriality of `AbelianizedCoinvariants.map` under composition of equivariant
homomorphisms. -/
@[simp]
theorem map_comp (f : M →* N) (hf : ∀ (q : Q) (m : M), f (q • m) = q • f m)
    (g : N →* P) (hg : ∀ (q : Q) (n : N), g (q • n) = q • g n) :
    (map Q g hg).comp (map Q f hf) =
      map Q (g.comp f) (fun q m ↦ by simp [hf q m, hg q (f m)]) :=
  hom_ext (by rfl)

/-- Canonical isomorphism `AbelianizedCoinvariants Q M ≃* AbelianizedCoinvariants Q N` induced by a
`Q`-equivariant group isomorphism `e : M ≃* N`. -/
def congr (e : M ≃* N) (he : ∀ (q : Q) (m : M), e (q • m) = q • e m) :
    AbelianizedCoinvariants Q M ≃* AbelianizedCoinvariants Q N :=
  MonoidHom.toMulEquiv
    (map Q e.toMonoidHom he)
    (map Q e.symm.toMonoidHom fun q n ↦ e.injective <| by simp [he])
    (hom_ext <| MonoidHom.ext fun m ↦ by simp)
    (hom_ext <| MonoidHom.ext fun n ↦ by simp)

/-- Definitional expansion of `AbelianizedCoinvariants.congr`. -/
theorem congr_def (e : M ≃* N) (he : ∀ (q : Q) (m : M), e (q • m) = q • e m) :
    (congr Q e he).toMonoidHom = map Q e.toMonoidHom he := by rfl

variable {Q} in
/-- Evaluating `AbelianizedCoinvariants.congr Q e he` on `mk Q m` gives `mk Q (e m)`. -/
@[simp, grind =]
theorem congr_mk (e : M ≃* N) (he : ∀ (q : Q) (m : M), e (q • m) = q • e m) (m : M) :
    congr Q e he (mk Q m) = mk Q (e m) := by rfl

variable {Q} in
/-- Evaluating `(AbelianizedCoinvariants.congr Q e he).symm` on `mk Q n` gives
`mk Q (e.symm n)`. -/
@[grind =]
theorem congr_symm_mk (e : M ≃* N) (he : ∀ (q : Q) (m : M), e (q • m) = q • e m) (n : N) :
    (congr Q e he).symm (mk Q n) = mk Q (e.symm n) := by rfl

/-- `AbelianizedCoinvariants.congr` sends the identity equivalence to `MulEquiv.refl`. -/
@[simp]
theorem congr_refl :
    congr Q (MulEquiv.refl M) (fun _ _ ↦ rfl) = MulEquiv.refl (AbelianizedCoinvariants Q M) :=
  mulEquiv_ext fun _ ↦ by rfl

variable {Q} in
/-- The inverse of `AbelianizedCoinvariants.congr Q e he` is induced by `e.symm`. -/
@[simp]
theorem congr_symm (e : M ≃* N) (he : ∀ (q : Q) (m : M), e (q • m) = q • e m) :
    (congr Q e he).symm = congr Q e.symm (fun q n ↦ e.injective <| by simp [he]) := by rfl

variable {Q} in
/-- `AbelianizedCoinvariants.congr` preserves composition of equivariant isomorphisms. -/
@[simp]
theorem congr_trans (e₁ : M ≃* N) (he₁ : ∀ (q : Q) (m : M), e₁ (q • m) = q • e₁ m)
    (e₂ : N ≃* P) (he₂ : ∀ (q : Q) (n : N), e₂ (q • n) = q • e₂ n) :
    (congr Q e₁ he₁).trans (congr Q e₂ he₂) =
      congr Q (e₁.trans e₂) (fun q m ↦ by simp [he₁ q m, he₂ q (e₁ m)]) :=
  mulEquiv_ext fun _ ↦ by rfl

end Functoriality

section TrivialAction

variable {Q M : Type*} [Monoid Q] [Group M] [MulDistribMulAction Q M]

/-- When `Q` acts trivially on `M`, `AbelianizedCoinvariants Q M` is canonically isomorphic to
`Abelianization M`. -/
def mulEquivAbelianizationOfTrivial (htriv : ∀ (q : Q) (m : M), q • m = m) :
    AbelianizedCoinvariants Q M ≃* Group.Abelianization M :=
  MonoidHom.toMulEquiv
    (desc Group.Abelianization.of fun q m ↦ by rw [htriv q m])
    (Group.Abelianization.lift (mk Q))
    (hom_ext (by rfl))
    (Group.Abelianization.hom_ext _ _ (by rfl))

/-- Definitional expansion of `AbelianizedCoinvariants.mulEquivAbelianizationOfTrivial`. -/
theorem mulEquivAbelianizationOfTrivial_def (htriv : ∀ (q : Q) (m : M), q • m = m) :
    (mulEquivAbelianizationOfTrivial htriv).toMonoidHom =
      desc Group.Abelianization.of (fun q m ↦ by rw [htriv q m]) := by rfl

/-- Evaluating `mulEquivAbelianizationOfTrivial htriv` on `mk Q m` gives `Abelianization.of m`. -/
@[simp, grind =]
theorem mulEquivAbelianizationOfTrivial_mk (htriv : ∀ (q : Q) (m : M), q • m = m) (m : M) :
    mulEquivAbelianizationOfTrivial htriv (mk Q m) = Group.Abelianization.of m := by rfl

/-- Evaluating `(mulEquivAbelianizationOfTrivial htriv).symm` on `Abelianization.of m` gives
`mk Q m`. -/
@[simp, grind =]
theorem mulEquivAbelianizationOfTrivial_symm_of (htriv : ∀ (q : Q) (m : M), q • m = m) (m : M) :
    (mulEquivAbelianizationOfTrivial htriv).symm (Group.Abelianization.of m) = mk Q m := by rfl

end TrivialAction

end AbelianizedCoinvariants

end MulDistribMulAction

/-! ### 2. Induced action on `Abelianization` and conjugation coinvariants -/

namespace QuotientGroup

/-- For any normal subgroup `N ◁ G`, the ambient-commutator quotient
`N ⧸ (⁅⊤, N⁆).subgroupOf N` has commutative multiplication. -/
instance instIsMulCommutativeQuotientCommutatorSubgroupOf {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] :
    IsMulCommutative (N ⧸ (⁅(⊤ : Subgroup G), N⁆).subgroupOf N) := by
  refine Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr ?_
  rw [commutator_def, Subgroup.commutator_le]
  rintro a - b -
  rw [Subgroup.mem_subgroupOf]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top (a : G)) b.2

end QuotientGroup

namespace Abelianization

section ActionAndCoinvariants

variable (Q M : Type*) [Monoid Q] [Group M] [MulDistribMulAction Q M]

/-- Any multiplicative distributive action of a monoid `Q` on a group `M` descends via
`Abelianization.map` to a multiplicative distributive action of `Q` on `Abelianization M`. -/
instance instMulDistribMulAction : MulDistribMulAction Q (Group.Abelianization M) where
  smul q := Group.Abelianization.map (MulDistribMulAction.toMonoidHom M q)
  one_smul x := DFunLike.congr_fun
    (Group.Abelianization.hom_ext
      (Group.Abelianization.map (MulDistribMulAction.toMonoidHom M (1 : Q)))
      (MonoidHom.id _) (MonoidHom.ext fun m ↦ by simp)) x
  mul_smul q₁ q₂ x := DFunLike.congr_fun
    (Group.Abelianization.hom_ext
      (Group.Abelianization.map (MulDistribMulAction.toMonoidHom M (q₁ * q₂)))
      ((Group.Abelianization.map (MulDistribMulAction.toMonoidHom M q₁)).comp
        (Group.Abelianization.map (MulDistribMulAction.toMonoidHom M q₂)))
      (MonoidHom.ext fun m ↦ by simp [mul_smul])) x
  smul_mul q := map_mul _
  smul_one q := map_one _

variable {Q M} in
/-- The induced action of `Q` on `Abelianization M` satisfies `q • of m = of (q • m)`. -/
@[simp, grind =]
theorem smul_of (q : Q) (m : M) : q • Group.Abelianization.of m =
    Group.Abelianization.of (q • m) := by rfl

/-- Canonical isomorphism `(M^ab)_Q ≃* M^ab_Q` identifying the `Q`-coinvariants of
`Abelianization M` with the abelianized `Q`-coinvariants of `M`. -/
def coinvariantsMulEquiv :
    MulDistribMulAction.AbelianizedCoinvariants Q (Group.Abelianization M) ≃*
      MulDistribMulAction.AbelianizedCoinvariants Q M :=
  MonoidHom.toMulEquiv
    (MulDistribMulAction.AbelianizedCoinvariants.desc
      (Group.Abelianization.lift (MulDistribMulAction.AbelianizedCoinvariants.mk Q))
      fun q x ↦ by
        induction x using QuotientGroup.induction_on with
        | H m =>
          change Group.Abelianization.lift (MulDistribMulAction.AbelianizedCoinvariants.mk Q)
              (q • Group.Abelianization.of m) =
            Group.Abelianization.lift (MulDistribMulAction.AbelianizedCoinvariants.mk Q)
              (Group.Abelianization.of m)
          simp)
    (MulDistribMulAction.AbelianizedCoinvariants.desc
      ((MulDistribMulAction.AbelianizedCoinvariants.mk Q).comp Group.Abelianization.of)
      fun q m ↦ by
        change MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of (q • m)) =
          MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of m)
        rw [← smul_of, MulDistribMulAction.AbelianizedCoinvariants.mk_smul])
    (MulDistribMulAction.AbelianizedCoinvariants.hom_ext <|
      Group.Abelianization.hom_ext _ _ (by rfl))
    (MulDistribMulAction.AbelianizedCoinvariants.hom_ext (by rfl))

/-- Definitional expansion of `Abelianization.coinvariantsMulEquiv` on classes. -/
theorem coinvariantsMulEquiv_def :
    (coinvariantsMulEquiv Q M).toMonoidHom.comp
        ((MulDistribMulAction.AbelianizedCoinvariants.mk Q).comp Group.Abelianization.of) =
      MulDistribMulAction.AbelianizedCoinvariants.mk Q := by rfl

variable {Q M} in
/-- Evaluating `Abelianization.coinvariantsMulEquiv Q M` on `mk Q (of m)` gives `mk Q m`. -/
@[simp, grind =]
theorem coinvariantsMulEquiv_mk_of (m : M) :
    coinvariantsMulEquiv Q M
        (MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of m)) =
      MulDistribMulAction.AbelianizedCoinvariants.mk Q m := by rfl

variable {Q M} in
/-- Evaluating `(Abelianization.coinvariantsMulEquiv Q M).symm` on `mk Q m` gives
`mk Q (of m)`. -/
@[simp, grind =]
theorem coinvariantsMulEquiv_symm_mk (m : M) :
    (coinvariantsMulEquiv Q M).symm (MulDistribMulAction.AbelianizedCoinvariants.mk Q m) =
      MulDistribMulAction.AbelianizedCoinvariants.mk Q (Group.Abelianization.of m) := by rfl

end ActionAndCoinvariants

section ConjugationCoinvariants

variable {G : Type*} [Group G] (N : Subgroup G) [N.Normal]

private lemma conjNormal_eq_in_ambientCommutator (q : G ⧸ N) (x : Group.Abelianization N) :
    Group.Abelianization.lift (QuotientGroup.mk' ((⁅(⊤ : Subgroup G), N⁆).subgroupOf N)) (q • x) =
      Group.Abelianization.lift (QuotientGroup.mk' ((⁅(⊤ : Subgroup G), N⁆).subgroupOf N)) x := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  induction x using QuotientGroup.induction_on with
  | H n =>
    change Group.Abelianization.lift (QuotientGroup.mk' ((⁅(⊤ : Subgroup G), N⁆).subgroupOf N))
        ((g : G ⧸ N) • Group.Abelianization.of n) =
      Group.Abelianization.lift (QuotientGroup.mk' ((⁅(⊤ : Subgroup G),
        N⁆).subgroupOf N)) (Group.Abelianization.of n)
    rw [Group.Abelianization.mk_smul_of, Group.Abelianization.lift_apply_of,
      Group.Abelianization.lift_apply_of, ← mul_inv_eq_one, ← map_inv, ← map_mul,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
    have hcomm : ((MulAut.conjNormal g n * n⁻¹ : N) : G) = ⁅g, (n : G)⁆ := by
      simp [commutatorElement_def, mul_assoc]
    rw [hcomm]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) n.2

private lemma subgroupOf_commutator_le_ker_mk_of :
    (⁅(⊤ : Subgroup G), N⁆).subgroupOf N ≤
      ((MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N)).comp
        (Group.Abelianization.of : N →* Group.Abelianization N)).ker := by
  let η : N →* MulDistribMulAction.AbelianizedCoinvariants (G ⧸ N) (Group.Abelianization N) :=
    (MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N)).comp Group.Abelianization.of
  have hle : ⁅(⊤ : Subgroup G), N⁆ ≤ η.ker.map N.subtype := by
    rw [Subgroup.commutator_le]
    rintro g - m hm
    let n : N := ⟨m, hm⟩
    refine ⟨MulAut.conjNormal g n * n⁻¹, ?_, by simp [n, commutatorElement_def, mul_assoc]⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker]
    change MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N)
      (Group.Abelianization.of (MulAut.conjNormal g n * n⁻¹)) = 1
    rw [map_mul, map_inv, ← Group.Abelianization.mk_smul_of, map_mul, map_inv,
      MulDistribMulAction.AbelianizedCoinvariants.mk_smul, mul_inv_cancel]
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hle (Subgroup.mem_subgroupOf.mp hx)
  exact Subtype.ext hyx ▸ hy

/-- For a normal subgroup `N ◁ G`, the coinvariants `(N^ab)_{G ⧸ N}` of the conjugation action of
`G ⧸ N` on `Abelianization N` are canonically isomorphic to `N ⧸ (⁅⊤, N⁆).subgroupOf N`. -/
noncomputable def conjCoinvariantsMulEquiv :
    MulDistribMulAction.AbelianizedCoinvariants (G ⧸ N) (Group.Abelianization N) ≃*
      N ⧸ (⁅(⊤ : Subgroup G), N⁆).subgroupOf N :=
  MonoidHom.toMulEquiv
    (MulDistribMulAction.AbelianizedCoinvariants.desc
      (Group.Abelianization.lift (QuotientGroup.mk' ((⁅(⊤ : Subgroup G), N⁆).subgroupOf N)))
      (conjNormal_eq_in_ambientCommutator N))
    (QuotientGroup.lift ((⁅(⊤ : Subgroup G), N⁆).subgroupOf N)
      ((MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N)).comp Group.Abelianization.of)
      fun _ hx ↦ MonoidHom.mem_ker.mp (subgroupOf_commutator_le_ker_mk_of N hx))
    (MulDistribMulAction.AbelianizedCoinvariants.hom_ext <|
      Group.Abelianization.hom_ext _ _ (by rfl))
    (MonoidHom.ext fun x ↦ QuotientGroup.induction_on x fun _ ↦ by rfl)

/-- Definitional formula for `(Abelianization.conjCoinvariantsMulEquiv N).toMonoidHom` on classes
`mk (G ⧸ N) (of n)`. -/
theorem conjCoinvariantsMulEquiv_def :
    (conjCoinvariantsMulEquiv N).toMonoidHom.comp
        ((MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N)).comp Group.Abelianization.of) =
      QuotientGroup.mk' ((⁅(⊤ : Subgroup G), N⁆).subgroupOf N) := by rfl

/-- Evaluating `Abelianization.conjCoinvariantsMulEquiv N` on `mk (G ⧸ N) (of n)` gives
`QuotientGroup.mk n`. -/
@[simp, grind =]
theorem conjCoinvariantsMulEquiv_mk_of (n : N) :
    conjCoinvariantsMulEquiv N
        (MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N) (Group.Abelianization.of n)) =
      QuotientGroup.mk n := by rfl

/-- Evaluating `(Abelianization.conjCoinvariantsMulEquiv N).symm` on `QuotientGroup.mk n` gives
`mk (G ⧸ N) (of n)`. -/
@[simp, grind =]
theorem conjCoinvariantsMulEquiv_symm_mk (n : N) :
    (conjCoinvariantsMulEquiv N).symm (QuotientGroup.mk n) =
      MulDistribMulAction.AbelianizedCoinvariants.mk (G ⧸ N) (Group.Abelianization.of n) := by rfl

end ConjugationCoinvariants

end Abelianization
