module

public import PaperLib.GroupTheory.Semigroup.FiniteStructure
public import PaperLib.GroupTheory.Semigroup.ReesQuotient
public import PaperLib.GroupTheory.Semigroup.Variant.Basic
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Congruence.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Order.Hom.BoundedLattice
public import Mathlib.Order.Hom.CompleteLattice

/-!
# Congruence Joins, Subsemigroup Lifts, and Congruences on Stable Regular $\mathcal{J}$-Classes

This module develops general, universe-polymorphic congruence theory for multiplicative structures
and semigroups, together with the normal-subgroup parametrization of congruences along stable
regular $\mathcal{J}$-classes:

1. **Congruence joins versus equivalence joins and subsemigroup restriction/lift**:
   For any `[Mul M]`, `Con.toSetoid : Con M → Setoid M` commutes with arbitrary joins and meets
   (`Con.toSetoid_sup`, `Con.toSetoid_sSup`, `Con.toSetoidCompleteLatticeHom`), and for any
   `[Semigroup S]`, `Semigroup.conGen_iff_eqvGen` characterizes `conGen r` as the equivalence
   closure of two-sided `WithOne S` transitions. For `T : Subsemigroup S`, restriction
   `Con.comapSubsemigroup T` and generated lift `Con.liftSubsemigroup T` form a Galois connection
   (`Con.gcLiftComapSubsemigroup`) that becomes a Galois coinsertion under any multiplicative
   retraction `φ : S →ₙ* T` (`Con.comapSubsemigroup_liftSubsemigroup_of_retract`) and on any
   idempotent local submonoid `PaperLib.Semigroup.localSubsemigroup S e`
   (`Semigroup.comapSubsemigroup_liftSubsemigroup_localSubsemigroup`).
2. **Idempotent criterion for $\mathcal{R}_x \cap \mathcal{L}_y$ products**:
   `Semigroup.mem_greenRClass_inter_greenLClass_mul_iff` proves that $x y \in R_x \cap L_y$ if and
   only if $L_x \cap R_y$ contains an idempotent.
3. **Stable $\mathcal{J}$-classes, linked relations $\nu_N$, and ideal-normal congruences**:
   `Semigroup.IsStableJClass` formalizes local stability of a $\mathcal{J}$-class $D$ and proves
   $D = D_{x_0}$ unconditionally (`Semigroup.IsStableJClass.eq_greenDClass`). For an idempotent
   `e : IdempotentPoset S` whose $\mathcal{J}$-class is stable and a normal subgroup
   `N : Subgroup (IdempotentPoset.MaximalSubgroup e)`, `Semigroup.nuRel e N` is contained in
   $\mathcal{H}$, forms an equivalence relation on $J_e$ parameterized by cosets of $N$ in egg-box
   coordinates, is independent of the chosen idempotent in $D_e$, assembles with any disjoint
   two-sided ideal $I$ below $J_e$ into a congruence `Semigroup.idealNormalCon` preserving `⊓` and
   `⊔` with `⊥` equal to `Semigroup.reesCon hI`, and recovers $(\sigma \cap \mathcal{H})|_{J_e}$ for
   every congruence `σ : Con S` via `Semigroup.conNormalSubgroup σ e`.
4. **Concrete non-vacuity witness**:
   `Semigroup.exists_strictChain_idealNormalCon_zmod_three` exhibits a strict three-level chain
   `reesCon hI = idealNormalCon ... ⊥ < idealNormalCon ... ⊤ < ⊤` on `(ZMod 3, *)`.

## Main declarations

- `Con.sSup_iff_eqvGen`, `Con.toSetoid_sSup`, `Con.iSup_iff_eqvGen`, `Con.toSetoid_iSup`,
  `Con.sup_iff_eqvGen`, `Con.toSetoid_sup`, `Con.toSetoid_inf`, `Con.toSetoidCompleteLatticeHom`.
- `Con.comapSubsemigroup`, `Con.restrictSubsemigroupInfTopHom`, `Con.liftSubsemigroup`,
  `Con.gcLiftComapSubsemigroup`, `Con.comapSubsemigroup_liftSubsemigroup_of_retract`,
  `Con.gciLiftSubsemigroupOfRetract`, `Con.comapSubsemigroup_iff_exists_of_retract`.
- `Semigroup.conGen_iff_eqvGen`, `Semigroup.comapSubsemigroup_iff_exists_of_mulWithOne_retract`,
  `Semigroup.comapSubsemigroup_localSubsemigroup_iff`,
  `Semigroup.comapSubsemigroup_liftSubsemigroup_localSubsemigroup`.
- `Semigroup.mem_greenRClass_inter_greenLClass_mul_iff`.
- `Semigroup.IsStableJClass`, `Semigroup.IsStable.isStableJClass_greenJClass`,
  `Semigroup.isStableJClass_greenJClass_of_isPeriodic`,
  `Semigroup.isStableJClass_greenJClass_of_finite`,
  `Semigroup.IsStableJClass.greenD_of_mem`, `Semigroup.IsStableJClass.eq_greenDClass`.
- `Semigroup.nuRel`, `Semigroup.IsStableJClass.mem_greenJClass_and_greenH_of_mulWithOne_eq`,
  `Semigroup.nuRel_sub_greenH`, `Semigroup.exists_eggboxCoord_of_isStableJClass`,
  `Semigroup.nuRel_maximalSubgroup_iff`, `Semigroup.nuRel_idempotent_iff`,
  `Semigroup.nuRel_le_nuRel_iff`, `Semigroup.nuRel.trans`, `Semigroup.nuRel_bot`,
  `Semigroup.nuRel_top`, `Semigroup.nuRel_inf`, `Semigroup.nuRel_sup`,
  `Semigroup.exists_normal_nuRel_eq_of_greenD`, `Semigroup.exists_normal_nuRel_eq_of_greenJ`.
- `Semigroup.idealNormalCon`, `Semigroup.idealNormalCon_bot_eq_reesCon`,
  `Semigroup.idealNormalCon_le_iff`, `Semigroup.idealNormalConOrderEmbedding`,
  `Semigroup.idealNormalCon_inf`, `Semigroup.idealNormalCon_sup`,
  `Semigroup.idealNormalConGroupConLatticeHom`.
- `Semigroup.conNormalSubgroup`, `Semigroup.instNormalConNormalSubgroup`,
  `Semigroup.con_inter_greenH_on_greenJClass_eq_nuRel`,
  `Semigroup.conNormalSubgroup_idealNormalCon`.
- `Semigroup.exists_strictChain_idealNormalCon_zmod_three`.

## Source correspondence

- J. M. Howie (1995), *Fundamentals of Semigroup Theory*, Oxford University Press,
  Propositions 1.5.9 and 2.3.7.
- J. East, J. D. Mitchell, N. Ruškuc, and M. Torpey (2018), *Congruence lattices of finite diagram
  monoids*, Adv. Math. 333, 931–1003, Lemmas 3.16–3.17 and Proposition 3.23.
- J. East and N. Ruškuc (2023), *Congruence lattices of ideals in categories and (twisted)
  Brauer and partition monoids*, Mem. Amer. Math. Soc. 284 (no. 1406), Lemma 2.8.
-/

public section

/-! ### 1. Congruence Joins, Equivalence Closure, and Subsemigroup Restriction/Lift -/

namespace Con

section EqvGenAndLattice

variable {M : Type*} [Mul M]

private lemma eqvGen_mul_right {r : M → M → Prop}
    (hr : ∀ ⦃a b : M⦄, r a b → ∀ y : M, r (a * y) (b * y)) {w x : M}
    (hwx : Relation.EqvGen r w x) (y : M) :
    Relation.EqvGen r (w * y) (x * y) := by
  induction hwx with
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ (hr hab y)
  | refl a => exact Relation.EqvGen.refl (a * y)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
private lemma eqvGen_mul_left {r : M → M → Prop}
    (hl : ∀ ⦃a b : M⦄, r a b → ∀ x : M, r (x * a) (x * b)) {y z : M}
    (hyz : Relation.EqvGen r y z) (x : M) :
    Relation.EqvGen r (x * y) (x * z) := by
  induction hyz with
  | rel _ _ hab => exact Relation.EqvGen.rel _ _ (hl hab x)
  | refl a => exact Relation.EqvGen.refl (x * a)
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
private def eqvGenConOfMul {r : M → M → Prop}
    (hl : ∀ ⦃a b : M⦄, r a b → ∀ x : M, r (x * a) (x * b))
    (hr : ∀ ⦃a b : M⦄, r a b → ∀ y : M, r (a * y) (b * y)) : Con M :=
  { Relation.EqvGen.setoid r with
    mul' := @fun _ x y _ hwx hyz ↦
      Relation.EqvGen.trans _ _ _ (eqvGen_mul_right hr hwx y) (eqvGen_mul_left hl hyz x) }
/-- The supremum `sSup S` of any set `S` of multiplicative congruences coincides pointwise with
the equivalence closure `Relation.EqvGen` of the union of relations in `S`. -/
theorem sSup_iff_eqvGen (S : Set (Con M)) {x y : M} :
    sSup S x y ↔ Relation.EqvGen (fun a b ↦ ∃ c ∈ S, c a b) x y := by
  let r : M → M → Prop := fun a b ↦ ∃ c ∈ S, c a b
  let C : Con M := eqvGenConOfMul (r := r)
    (fun _ _ ⟨c, hcS, hab⟩ z ↦ ⟨c, hcS, c.mul (c.refl z) hab⟩)
    (fun _ _ ⟨c, hcS, hab⟩ z ↦ ⟨c, hcS, c.mul hab (c.refl z)⟩)
  have hle₁ : sSup S ≤ C :=
    sSup_le fun c hcS a b hab ↦ Relation.EqvGen.rel a b (show r a b from ⟨c, hcS, hab⟩)
  have hle₂ : C ≤ sSup S :=
    Setoid.eqvGen_le (s := (sSup S).toSetoid) fun a b ⟨c, hcS, hab⟩ ↦ le_sSup hcS hab
  exact ⟨fun h ↦ hle₁ h, fun h ↦ hle₂ h⟩
/-- The forgetful map `Con.toSetoid` preserves arbitrary set suprema `sSup`. -/
theorem toSetoid_sSup (S : Set (Con M)) :
    (sSup S).toSetoid = sSup (Con.toSetoid '' S) := by
  ext x y
  rw [Con.rel_eq_coe, sSup_iff_eqvGen, Setoid.sSup_eq_eqvGen]
  change Relation.EqvGen _ x y ↔ Relation.EqvGen _ x y
  have hrel : (fun a b ↦ ∃ c ∈ S, c a b) =
      (fun a b ↦ ∃ r ∈ Con.toSetoid '' S, r a b) := by
    ext a b
    simp only [Set.mem_image, exists_exists_and_eq_and, Con.rel_eq_coe]
  rw [hrel]
/-- Indexed supremum `⨆ i, f i` in `Con M` coincides pointwise with `Relation.EqvGen`. -/
theorem iSup_iff_eqvGen {ι : Sort*} (f : ι → Con M) {x y : M} :
    (⨆ i, f i) x y ↔ Relation.EqvGen (fun a b ↦ ∃ i, f i a b) x y := by
  rw [iSup, sSup_iff_eqvGen]
  have hrel : (fun a b ↦ ∃ c ∈ Set.range f, c a b) = (fun a b ↦ ∃ i, f i a b) := by
    ext a b
    simp only [Set.mem_range, exists_exists_eq_and]
  rw [hrel]
/-- The forgetful map `Con.toSetoid` preserves indexed suprema `iSup`. -/
theorem toSetoid_iSup {ι : Sort*} (f : ι → Con M) :
    (⨆ i, f i).toSetoid = ⨆ i, (f i).toSetoid := by
  rw [iSup, toSetoid_sSup, ← Set.range_comp, iSup, Function.comp_def]
/-- Binary join `c ⊔ d` in `Con M` coincides pointwise with the equivalence closure
`Relation.EqvGen (fun a b ↦ c a b ∨ d a b)`. -/
theorem sup_iff_eqvGen (c d : Con M) {x y : M} :
    (c ⊔ d) x y ↔ Relation.EqvGen (fun a b ↦ c a b ∨ d a b) x y := by
  rw [← sSup_pair, sSup_iff_eqvGen]
  have hrel : (fun a b ↦ ∃ e ∈ ({c, d} : Set (Con M)), e a b) =
      (fun a b ↦ c a b ∨ d a b) := by
    ext a b
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, exists_eq_or_imp, exists_eq_left]
  rw [hrel]
/-- The underlying equivalence relation of the congruence join `c ⊔ d` equals the equivalence
relation join `c.toSetoid ⊔ d.toSetoid`. -/
theorem toSetoid_sup (c d : Con M) :
    (c ⊔ d).toSetoid = c.toSetoid ⊔ d.toSetoid := by
  ext x y
  rw [Con.rel_eq_coe, sup_iff_eqvGen, Setoid.sup_eq_eqvGen]
  rfl
/-- The underlying equivalence relation of the congruence meet `c ⊓ d` equals
`c.toSetoid ⊓ d.toSetoid`. -/
theorem toSetoid_inf (c d : Con M) :
    (c ⊓ d).toSetoid = c.toSetoid ⊓ d.toSetoid := by rfl

end EqvGenAndLattice

/-- Bundled `CompleteLatticeHom` embedding `Con M` into `Setoid M`. -/
def toSetoidCompleteLatticeHom (M : Type*) [Mul M] :
    CompleteLatticeHom (Con M) (Setoid M) where
  toFun := Con.toSetoid
  map_sInf' := Con.sInf_toSetoid
  map_sSup' := toSetoid_sSup
/-- Evaluation of `Con.toSetoidCompleteLatticeHom` on a congruence `c`. -/
@[simp, grind =]
theorem toSetoidCompleteLatticeHom_apply {M : Type*} [Mul M] (c : Con M) :
    toSetoidCompleteLatticeHom M c = c.toSetoid := by rfl

section SubsemigroupRestrictionAndLift

variable {S : Type*} [Mul S]

/-- Restriction $\sigma|_T$ of a congruence `σ : Con S` to a subsemigroup `T : Subsemigroup S`. -/
def comapSubsemigroup (T : Subsemigroup S) (σ : Con S) : Con T :=
  σ.comap Subtype.val (fun _ _ ↦ rfl)
/-- Definitional unfolding of `Con.comapSubsemigroup`. -/
lemma comapSubsemigroup_def (T : Subsemigroup S) (σ : Con S) :
    σ.comapSubsemigroup T = σ.comap Subtype.val (fun _ _ ↦ rfl) := by rfl
/-- Pointwise characterization of `Con.comapSubsemigroup`. -/
@[simp, grind =]
theorem comapSubsemigroup_rel {T : Subsemigroup S} {σ : Con S} {x y : T} :
    σ.comapSubsemigroup T x y ↔ σ (x : S) (y : S) := by rfl
/-- Restriction to a subsemigroup preserves `⊤`. -/
@[simp, grind =]
theorem comapSubsemigroup_top (T : Subsemigroup S) :
    (⊤ : Con S).comapSubsemigroup T = ⊤ := by rfl
/-- Restriction to a subsemigroup preserves `⊥`. -/
@[simp, grind =]
theorem comapSubsemigroup_bot (T : Subsemigroup S) :
    (⊥ : Con S).comapSubsemigroup T = ⊥ := by
  ext x y
  exact Subtype.ext_iff.symm
/-- Restriction to a subsemigroup preserves binary meets `⊓`. -/
@[simp, grind =]
theorem comapSubsemigroup_inf (T : Subsemigroup S) (σ₁ σ₂ : Con S) :
    (σ₁ ⊓ σ₂).comapSubsemigroup T = σ₁.comapSubsemigroup T ⊓ σ₂.comapSubsemigroup T := by rfl
/-- Monotonicity of `Con.comapSubsemigroup T`. -/
theorem comapSubsemigroup_mono (T : Subsemigroup S) :
    Monotone (comapSubsemigroup T) :=
  fun _ _ h _ _ hxy ↦ h hxy
/-- Bundled `InfTopHom` for congruence restriction to a subsemigroup `T`. -/
def restrictSubsemigroupInfTopHom (T : Subsemigroup S) : InfTopHom (Con S) (Con T) where
  toFun := comapSubsemigroup T
  map_inf' := comapSubsemigroup_inf T
  map_top' := comapSubsemigroup_top T
/-- Evaluation of `Con.restrictSubsemigroupInfTopHom` on a congruence `σ`. -/
@[simp, grind =]
theorem restrictSubsemigroupInfTopHom_apply (T : Subsemigroup S) (σ : Con S) :
    restrictSubsemigroupInfTopHom T σ = σ.comapSubsemigroup T := by rfl
/-- The congruence $\xi^\sharp$ on `S` generated by a congruence `ξ : Con T` on a subsemigroup
`T : Subsemigroup S`. -/
def liftSubsemigroup (T : Subsemigroup S) (ξ : Con T) : Con S :=
  conGen fun a b : S ↦ ∃ x y : T, (x : S) = a ∧ (y : S) = b ∧ ξ x y
/-- Definitional unfolding of `Con.liftSubsemigroup`. -/
lemma liftSubsemigroup_def (T : Subsemigroup S) (ξ : Con T) :
    liftSubsemigroup T ξ =
      conGen fun a b : S ↦ ∃ x y : T, (x : S) = a ∧ (y : S) = b ∧ ξ x y := by rfl
/-- Adjunction inequality `Con.liftSubsemigroup T ξ ≤ σ ↔ ξ ≤ σ.comapSubsemigroup T`. -/
@[simp, grind =]
theorem liftSubsemigroup_le_iff {T : Subsemigroup S} {ξ : Con T} {σ : Con S} :
    liftSubsemigroup T ξ ≤ σ ↔ ξ ≤ σ.comapSubsemigroup T := by
  rw [liftSubsemigroup_def, conGen_le]
  exact ⟨fun h x y hxy ↦ h (x : S) (y : S) ⟨x, y, rfl, rfl, hxy⟩,
    fun h _ _ ⟨_, _, hx, hy, hxy⟩ ↦ hx ▸ hy ▸ h hxy⟩
/-- Galois connection between `Con.liftSubsemigroup T` and `Con.comapSubsemigroup T`. -/
theorem gcLiftComapSubsemigroup (T : Subsemigroup S) :
    GaloisConnection (liftSubsemigroup T) (comapSubsemigroup T) :=
  fun _ _ ↦ liftSubsemigroup_le_iff
/-- Every congruence `ξ : Con T` is contained in the restriction of its generated lift on `S`. -/
theorem le_comapSubsemigroup_liftSubsemigroup (T : Subsemigroup S) (ξ : Con T) :
    ξ ≤ (liftSubsemigroup T ξ).comapSubsemigroup T :=
  (gcLiftComapSubsemigroup T).le_u_l ξ
/-- Monotonicity of `Con.liftSubsemigroup T`. -/
theorem liftSubsemigroup_mono (T : Subsemigroup S) :
    Monotone (liftSubsemigroup T) :=
  (gcLiftComapSubsemigroup T).monotone_l
/-- The congruence on `S` generated by `⊥ : Con T` is `⊥ : Con S`. -/
@[simp, grind =]
theorem liftSubsemigroup_bot (T : Subsemigroup S) :
    liftSubsemigroup T ⊥ = ⊥ :=
  (gcLiftComapSubsemigroup T).l_bot
/-- `Con.liftSubsemigroup T` preserves binary joins `⊔`. -/
@[simp, grind =]
theorem liftSubsemigroup_sup (T : Subsemigroup S) (ξ₁ ξ₂ : Con T) :
    liftSubsemigroup T (ξ₁ ⊔ ξ₂) = liftSubsemigroup T ξ₁ ⊔ liftSubsemigroup T ξ₂ :=
  (gcLiftComapSubsemigroup T).l_sup
/-- `Con.liftSubsemigroup T` preserves set suprema `sSup`. -/
theorem liftSubsemigroup_sSup (T : Subsemigroup S) (U : Set (Con T)) :
    liftSubsemigroup T (sSup U) = ⨆ ξ ∈ U, liftSubsemigroup T ξ :=
  (gcLiftComapSubsemigroup T).l_sSup
/-- `Con.liftSubsemigroup T` preserves indexed suprema `iSup`. -/
theorem liftSubsemigroup_iSup {ι : Sort*} (T : Subsemigroup S) (f : ι → Con T) :
    liftSubsemigroup T (⨆ i, f i) = ⨆ i, liftSubsemigroup T (f i) :=
  (gcLiftComapSubsemigroup T).l_iSup
/-- Under a multiplicative retraction `φ : S →ₙ* T` (`∀ t : T, φ (t : S) = t`), restricting the
generated congruence `Con.liftSubsemigroup T ξ` back to `T` recovers `ξ` exactly. -/
theorem comapSubsemigroup_liftSubsemigroup_of_retract {T : Subsemigroup S} (φ : S →ₙ* T)
    (hφ : ∀ t : T, φ (t : S) = t) (ξ : Con T) :
    (liftSubsemigroup T ξ).comapSubsemigroup T = ξ := by
  refine le_antisymm ?_ (le_comapSubsemigroup_liftSubsemigroup T ξ)
  have hle : liftSubsemigroup T ξ ≤ ξ.comap φ φ.map_mul :=
    conGen_le.mpr fun _ _ ⟨x, y, hx, hy, hxy⟩ ↦ by
      subst hx; subst hy
      simpa only [comap_rel, hφ] using hxy
  intro x y hxy
  simpa only [comap_rel, hφ] using hle hxy
/-- Bundled `GaloisCoinsertion` of `Con T` into `Con S` (`u ∘ l = id`) induced by a multiplicative
retraction `φ : S →ₙ* T`. -/
def gciLiftSubsemigroupOfRetract {T : Subsemigroup S} (φ : S →ₙ* T)
    (hφ : ∀ t : T, φ (t : S) = t) :
    GaloisCoinsertion (liftSubsemigroup T) (comapSubsemigroup T) where
  choice σ _ := σ.comapSubsemigroup T
  gc := gcLiftComapSubsemigroup T
  u_l_le ξ := (comapSubsemigroup_liftSubsemigroup_of_retract φ hφ ξ).le
  choice_eq _ _ := rfl
/-- For any retraction `φ : S → T` (`∀ t : T, φ (t : S) = t`) respected by `σ : Con S`, the
restricted congruence `σ.comapSubsemigroup T` coincides with the direct image of `σ` under `φ`. -/
theorem comapSubsemigroup_iff_exists_of_retract {T : Subsemigroup S} {φ : S → T}
    (hφ : ∀ t : T, φ (t : S) = t) {σ : Con S}
    (hσ : ∀ ⦃f g : S⦄, σ f g → σ (φ f : S) (φ g : S)) (x y : T) :
    σ.comapSubsemigroup T x y ↔ ∃ f g : S, σ f g ∧ φ f = x ∧ φ g = y :=
  ⟨fun hxy ↦ ⟨(x : S), (y : S), hxy, hφ x, hφ y⟩,
    fun ⟨_, _, hfg, hx, hy⟩ ↦ hx ▸ hy ▸ hσ hfg⟩

end SubsemigroupRestrictionAndLift

end Con

namespace Semigroup

section SemigroupConGenAndLocalMonoid

variable {S : Type*} [Semigroup S]

private lemma con_mulWithOne {σ : Con S} {u v p q : S} (huv : σ u v) {a b : WithOne S}
    (hp : a * (u : WithOne S) * b = (p : WithOne S))
    (hq : a * (v : WithOne S) * b = (q : WithOne S)) : σ p q := by
  have hleft : σ (mulWithOneLeft a u) (mulWithOneLeft a v) :=
    WithOne.cases_on a huv fun s ↦ σ.mul (σ.refl s) huv
  have hboth : σ (mulWithOneRight (mulWithOneLeft a u) b)
      (mulWithOneRight (mulWithOneLeft a v) b) :=
    WithOne.cases_on b hleft fun t ↦ σ.mul hleft (σ.refl t)
  have hp' : mulWithOneRight (mulWithOneLeft a u) b = p :=
    WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneLeft, hp])
  have hq' : mulWithOneRight (mulWithOneLeft a v) b = q :=
    WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneLeft, hq])
  rwa [hp', hq'] at hboth
/-- **Howie's characterization of generated semigroup congruences**: on any semigroup `S`,
`conGen r x y` holds if and only if `x` and `y` are linked by an `EqvGen`-chain of elementary
two-sided `WithOne S` transitions `a * u * b` to `a * v * b` with `r u v`. -/
theorem conGen_iff_eqvGen (r : S → S → Prop) {x y : S} :
    conGen r x y ↔
      Relation.EqvGen
        (fun p q : S ↦ ∃ u v : S, r u v ∧
          ∃ a b : WithOne S,
            a * (u : WithOne S) * b = (p : WithOne S) ∧
            a * (v : WithOne S) * b = (q : WithOne S)) x y := by
  let step : S → S → Prop := fun p q ↦ ∃ u v : S, r u v ∧
    ∃ a b : WithOne S, a * (u : WithOne S) * b = (p : WithOne S) ∧
      a * (v : WithOne S) * b = (q : WithOne S)
  have hl : ∀ ⦃p q : S⦄, step p q → ∀ z : S, step (z * p) (z * q) := by
    rintro p q ⟨u, v, huv, a, b, hp, hq⟩ z
    exact ⟨u, v, huv, (z : WithOne S) * a, b,
      by rw [WithOne.coe_mul, mul_assoc (z : WithOne S) a, mul_assoc (z : WithOne S), hp],
      by rw [WithOne.coe_mul, mul_assoc (z : WithOne S) a, mul_assoc (z : WithOne S), hq]⟩
  have hr : ∀ ⦃p q : S⦄, step p q → ∀ z : S, step (p * z) (q * z) := by
    rintro p q ⟨u, v, huv, a, b, hp, hq⟩ z
    exact ⟨u, v, huv, a, b * (z : WithOne S),
      by rw [WithOne.coe_mul, ← mul_assoc _ b, hp],
      by rw [WithOne.coe_mul, ← mul_assoc _ b, hq]⟩
  have hm_right : ∀ {w₁ w₂ : S}, Relation.EqvGen step w₁ w₂ → ∀ z : S,
      Relation.EqvGen step (w₁ * z) (w₂ * z) := by
    intro w₁ w₂ hw z
    induction hw with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (hr h z)
    | refl a => exact Relation.EqvGen.refl (a * z)
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  have hm_left : ∀ {y₁ y₂ : S}, Relation.EqvGen step y₁ y₂ → ∀ z : S,
      Relation.EqvGen step (z * y₁) (z * y₂) := by
    intro y₁ y₂ hy z
    induction hy with
    | rel _ _ h => exact Relation.EqvGen.rel _ _ (hl h z)
    | refl a => exact Relation.EqvGen.refl (z * a)
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  let C : Con S :=
    { Relation.EqvGen.setoid step with
      mul' := @fun _ x' y' _ h₁ h₂ ↦
        Relation.EqvGen.trans _ _ _ (hm_right h₁ y') (hm_left h₂ x') }
  have hle₁ : conGen r ≤ C :=
    Con.conGen_le.mpr fun u v huv ↦ Relation.EqvGen.rel u v
      ⟨u, v, huv, 1, 1, by rw [one_mul, mul_one], by rw [one_mul, mul_one]⟩
  have hle₂ : C ≤ conGen r :=
    Setoid.eqvGen_le (s := (conGen r).toSetoid) fun p q ⟨u, v, huv, a, b, hp, hq⟩ ↦
      con_mulWithOne (ConGen.Rel.of u v huv) hp hq
  exact ⟨fun h ↦ hle₁ h, fun h ↦ hle₂ h⟩
/-- Whenever a retraction `φ : S → T` onto a subsemigroup `T : Subsemigroup S` is given by a
two-sided `WithOne S` translation `s ↦ a * s * b`, every congruence `σ : Con S` restricts to `T`
as the direct image of `σ` under `φ`. -/
theorem comapSubsemigroup_iff_exists_of_mulWithOne_retract {T : Subsemigroup S} {φ : S → T}
    (hφ : ∀ t : T, φ (t : S) = t)
    (htrans : ∃ a b : WithOne S, ∀ s : S, ((φ s : T) : WithOne S) = a * (s : WithOne S) * b)
    (σ : Con S) (x y : T) :
    σ.comapSubsemigroup T x y ↔ ∃ f g : S, σ f g ∧ φ f = x ∧ φ g = y := by
  obtain ⟨a, b, hab⟩ := htrans
  exact Con.comapSubsemigroup_iff_exists_of_retract hφ
    (fun _ _ hfg ↦ con_mulWithOne hfg (hab _).symm (hab _).symm) x y
open PaperLib.Semigroup (localSubsemigroup mkLocal coe_mkLocal)

private lemma mkLocal_coe_of_isIdempotentElem {e : S} (he : IsIdempotentElem e)
    (t : localSubsemigroup S e) : mkLocal e (t : S) = t := by
  obtain ⟨u, hu⟩ := t.2
  refine Subtype.ext ?_
  calc (mkLocal e (t : S) : S) = e * (e * u * e) * e := by rw [coe_mkLocal, ← hu]
    _ = (e * e) * u * (e * e) := by simp only [mul_assoc]
    _ = (t : S) := by rw [he.eq, hu]
/-- On the local submonoid `PaperLib.Semigroup.localSubsemigroup S e` ($e S e$) at an idempotent
$e \in E(S)$, the restriction $\sigma|_{e S e}$ of any congruence `σ : Con S` coincides with the
image of `σ` under the sandwich retraction `PaperLib.Semigroup.mkLocal e : s ↦ e * s * e`. -/
theorem comapSubsemigroup_localSubsemigroup_iff {e : S} (he : IsIdempotentElem e) (σ : Con S)
    (x y : localSubsemigroup S e) :
    σ.comapSubsemigroup (localSubsemigroup S e) x y ↔
      ∃ f g : S, σ f g ∧ mkLocal e f = x ∧ mkLocal e g = y :=
  comapSubsemigroup_iff_exists_of_mulWithOne_retract (mkLocal_coe_of_isIdempotentElem he)
    ⟨e, e, fun s ↦ by rw [coe_mkLocal, WithOne.coe_mul, WithOne.coe_mul]⟩ σ x y
/-- On the local submonoid `PaperLib.Semigroup.localSubsemigroup S e` ($e S e$) at an idempotent
$e \in E(S)$, restricting the generated congruence
`Con.liftSubsemigroup (PaperLib.Semigroup.localSubsemigroup S e) ξ` back to
`PaperLib.Semigroup.localSubsemigroup S e` recovers `ξ` for every
`ξ : Con (PaperLib.Semigroup.localSubsemigroup S e)`. -/
theorem comapSubsemigroup_liftSubsemigroup_localSubsemigroup {e : S} (he : IsIdempotentElem e)
    (ξ : Con (localSubsemigroup S e)) :
    (Con.liftSubsemigroup (localSubsemigroup S e) ξ).comapSubsemigroup (localSubsemigroup S e) =
      ξ := by
  refine le_antisymm (fun x y hxy ↦ ?_)
    (Con.le_comapSubsemigroup_liftSubsemigroup (localSubsemigroup S e) ξ)
  rw [Con.comapSubsemigroup_rel, Con.liftSubsemigroup_def, conGen_iff_eqvGen] at hxy
  suffices hgen : ∀ p q : S,
      Relation.EqvGen
        (fun p q : S ↦ ∃ u v : S,
          (∃ x' y' : localSubsemigroup S e, (x' : S) = u ∧ (y' : S) = v ∧ ξ x' y') ∧
          ∃ a b : WithOne S,
            a * (u : WithOne S) * b = (p : WithOne S) ∧
            a * (v : WithOne S) * b = (q : WithOne S)) p q →
      ξ (mkLocal e p) (mkLocal e q) by
    simpa only [mkLocal_coe_of_isIdempotentElem he] using hgen (x : S) (y : S) hxy
  intro p q hpq
  induction hpq with
  | refl s => exact ξ.refl (mkLocal e s)
  | symm _ _ _ ih => exact ξ.symm ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ξ.trans ih₁ ih₂
  | rel p' q' hstep =>
    rcases hstep with ⟨_, _, ⟨u, v, rfl, rfl, huv⟩, a, b, hp, hq⟩
    let aLoc : localSubsemigroup S e := mkLocal e (mulWithOneRight e a)
    let bLoc : localSubsemigroup S e := mkLocal e (mulWithOneLeft b e)
    have hmul : ∀ w : localSubsemigroup S e, ∀ r : S,
        a * ((w : S) : WithOne S) * b = (r : WithOne S) → aLoc * w * bLoc = mkLocal e r := by
      intro w r hwr
      have hw : e * (w : S) * e = (w : S) :=
        (coe_mkLocal e (w : S)).symm.trans
          (congrArg Subtype.val (mkLocal_coe_of_isIdempotentElem he w))
      have ha_coe : ((aLoc : S) : WithOne S) = (e : WithOne S) * a * (e : WithOne S) := by
        change ((e * mulWithOneRight e a * e : S) : WithOne S) = _
        rw [WithOne.coe_mul, WithOne.coe_mul, coe_mulWithOneRight, ← mul_assoc (e : WithOne S),
          ← WithOne.coe_mul, he.eq]
      have hb_coe : ((bLoc : S) : WithOne S) = (e : WithOne S) * b * (e : WithOne S) := by
        change ((e * mulWithOneLeft b e * e : S) : WithOne S) = _
        calc ((e * mulWithOneLeft b e * e : S) : WithOne S)
            = (e : WithOne S) * (b * ((e * e : S) : WithOne S)) := by
              simp only [WithOne.coe_mul, coe_mulWithOneLeft, mul_assoc]
          _ = (e : WithOne S) * b * (e : WithOne S) := by rw [he.eq, mul_assoc]
      refine Subtype.ext (WithOne.coe_inj.mp ?_)
      calc (((aLoc * w * bLoc : localSubsemigroup S e) : S) : WithOne S)
          = ((aLoc : S) : WithOne S) * ((w : S) : WithOne S) * ((bLoc : S) : WithOne S) := by
            simp only [MulMemClass.coe_mul, WithOne.coe_mul]
        _ = (e : WithOne S) * (a * ((e * (w : S) * e : S) : WithOne S) * b) *
              (e : WithOne S) := by
            rw [ha_coe, hb_coe]
            simp only [WithOne.coe_mul, mul_assoc]
        _ = ((mkLocal e r : S) : WithOne S) := by
            rw [hw, hwr, coe_mkLocal, WithOne.coe_mul, WithOne.coe_mul]
    rw [← hmul u p' hp, ← hmul v q' hq]
    exact ξ.mul (ξ.mul (ξ.refl aLoc) huv) (ξ.refl bLoc)

end SemigroupConGenAndLocalMonoid

/-! ### 2. Two-Way Idempotent Criterion for $x y \in R_x \cap L_y$ -/

section MillerCliffordIff

/-- **Two-way Miller–Clifford idempotent criterion**: in any semigroup $S$, the product $x y$
belongs to $R_x \cap L_y$ if and only if $L_x \cap R_y$ contains an idempotent element. -/
theorem mem_greenRClass_inter_greenLClass_mul_iff {S : Type*} [Semigroup S] (x y : S) :
    x * y ∈ greenRClass x ∩ greenLClass y ↔
      ∃ e ∈ greenLClass x ∩ greenRClass y, IsIdempotentElem e := by
  refine ⟨fun ⟨hR, hL⟩ ↦ ?_, fun ⟨e, ⟨hLx, hRy⟩, he⟩ ↦ ?_⟩
  · obtain ⟨e, he, hLxe, hRey⟩ :=
      exists_isIdempotentElem_greenL_greenR_of_greenRLE_greenLLE hR.symm.1 hL.symm.1
    exact ⟨e, ⟨hLxe.symm, hRey⟩, he⟩
  · have hxe : x * e = x := he.mul_eq_left_of_greenLLE hLx.symm.1
    have hey : e * y = y := he.mul_eq_right_of_greenRLE hRy.symm.1
    obtain ⟨u, hu⟩ := hLx.1
    obtain ⟨v, hv⟩ := hRy.1
    refine ⟨⟨greenRLE_mul_right x y, ⟨v, ?_⟩⟩, ⟨greenLLE_mul_left x y, ⟨u, ?_⟩⟩⟩
    · rw [WithOne.coe_mul, mul_assoc, hv, ← WithOne.coe_mul, hxe]
    · rw [WithOne.coe_mul, ← mul_assoc, hu, ← WithOne.coe_mul, hey]

end MillerCliffordIff

/-! ### 3. Stable $\mathcal{J}$-Classes, Linked Relations $\nu_N$, and Congruences $R_{I, N}$ -/

section StableJClassAndNuRel

variable {S : Type*} [Semigroup S]

/-- A subset $D \subseteq S$ is a *stable $\mathcal{J}$-class* if $D = J_{x_0}$ for some $x_0 \in S$
and left/right multiplications preserving membership in $D$ preserve $\mathcal{L}$- and
$\mathcal{R}$-classes. -/
def IsStableJClass (D : Set S) : Prop :=
  (∃ x₀ : S, D = greenJClass x₀) ∧
    ∀ ⦃x a : S⦄, x ∈ D →
      (GreenJ x (a * x) → GreenL x (a * x)) ∧ (GreenJ x (x * a) → GreenR x (x * a))
/-- Definitional unfolding of `Semigroup.IsStableJClass`. -/
lemma isStableJClass_def (D : Set S) :
    IsStableJClass D =
      ((∃ x₀ : S, D = greenJClass x₀) ∧
        ∀ ⦃x a : S⦄, x ∈ D →
          (GreenJ x (a * x) → GreenL x (a * x)) ∧ (GreenJ x (x * a) → GreenR x (x * a))) := by rfl
/-- Simp characterization of `Semigroup.IsStableJClass`. -/
@[simp, grind =]
theorem isStableJClass_iff {D : Set S} :
    IsStableJClass D ↔
      (∃ x₀ : S, D = greenJClass x₀) ∧
        ∀ ⦃x a : S⦄, x ∈ D →
          (GreenJ x (a * x) → GreenL x (a * x)) ∧ (GreenJ x (x * a) → GreenR x (x * a)) := by rfl
/-- Every $\mathcal{J}$-class of a globally stable semigroup is a stable $\mathcal{J}$-class. -/
theorem IsStable.isStableJClass_greenJClass (hSt : IsStable S) (x₀ : S) :
    IsStableJClass (greenJClass x₀) :=
  ⟨⟨x₀, rfl⟩, fun x a _ ↦
    ⟨fun hJ ↦ ((hSt (a := x) (b := a)).2 hJ.symm).symm,
      fun hJ ↦ ((hSt (a := x) (b := a)).1 hJ.symm).symm⟩⟩
/-- Every $\mathcal{J}$-class of a periodic semigroup is a stable $\mathcal{J}$-class. -/
theorem isStableJClass_greenJClass_of_isPeriodic (hP : IsPeriodic S) (x₀ : S) :
    IsStableJClass (greenJClass x₀) :=
  (isStable_of_isPeriodic hP).isStableJClass_greenJClass x₀
/-- Every $\mathcal{J}$-class of a finite semigroup is a stable $\mathcal{J}$-class. -/
theorem isStableJClass_greenJClass_of_finite [Finite S] (x₀ : S) :
    IsStableJClass (greenJClass x₀) :=
  isStable_of_finite.isStableJClass_greenJClass x₀
/-- Left `WithOne S` stability on a stable $\mathcal{J}$-class $D$: if $x \in D$ and
$x \mathrel{\mathcal{J}} u x$ ($u \in S^1$), then $x \mathrel{\mathcal{L}} u x$. -/
theorem IsStableJClass.greenL_mulWithOneLeft {D : Set S} (hD : IsStableJClass D) {x : S}
    (hx : x ∈ D) (u : WithOne S) (hJ : GreenJ x (mulWithOneLeft u x)) :
    GreenL x (mulWithOneLeft u x) :=
  WithOne.cases_on u (fun _ ↦ GreenL.refl x) (fun _ hJa ↦ (hD.2 hx).1 hJa) hJ
/-- Right `WithOne S` stability on a stable $\mathcal{J}$-class $D$: if $x \in D$ and
$x \mathrel{\mathcal{J}} x u$ ($u \in S^1$), then $x \mathrel{\mathcal{R}} x u$. -/
theorem IsStableJClass.greenR_mulWithOneRight {D : Set S} (hD : IsStableJClass D) {x : S}
    (hx : x ∈ D) (u : WithOne S) (hJ : GreenJ x (mulWithOneRight x u)) :
    GreenR x (mulWithOneRight x u) :=
  WithOne.cases_on u (fun _ ↦ GreenR.refl x) (fun _ hJa ↦ (hD.2 hx).2 hJa) hJ
/-- Any two elements of a stable $\mathcal{J}$-class $D$ are $\mathcal{D}$-related. -/
theorem IsStableJClass.greenD_of_mem {D : Set S} (hD : IsStableJClass D) {x y : S}
    (hx : x ∈ D) (hy : y ∈ D) : GreenD x y := by
  obtain ⟨x₀, rfl⟩ := hD.1
  have hJxy : GreenJ x y := hx.trans hy.symm
  obtain ⟨u, v, huv⟩ := hJxy.1
  let w : S := mulWithOneRight y v
  have huw : mulWithOneLeft u w = x :=
    WithOne.coe_inj.mp (by rw [coe_mulWithOneLeft, coe_mulWithOneRight, ← mul_assoc, huv])
  have hJyw : GreenJ y w :=
    ⟨hJxy.2.trans ⟨u, 1, by rw [mul_one, ← coe_mulWithOneLeft, huw]⟩,
      ⟨1, v, by rw [one_mul, coe_mulWithOneRight]⟩⟩
  have hwD : w ∈ greenJClass x₀ := hJyw.symm.trans hy
  have hRyw : GreenR y w := hD.greenR_mulWithOneRight hy v hJyw
  have hLwx : GreenL w x :=
    huw ▸ hD.greenL_mulWithOneLeft hwD u (huw.symm ▸ hJyw.symm.trans hJxy.symm)
  exact ⟨w, hLwx.symm, hRyw.symm⟩
/-- Every stable $\mathcal{J}$-class $J_{x_0}$ coincides with the $\mathcal{D}$-class $D_{x_0}$. -/
theorem IsStableJClass.eq_greenDClass {x₀ : S} (hD : IsStableJClass (greenJClass x₀)) :
    greenJClass x₀ = greenDClass x₀ :=
  Set.ext fun _ ↦ ⟨fun hy ↦ hD.greenD_of_mem hy (GreenJ.refl x₀), GreenD.greenJ⟩
/-- Every element of a stable $\mathcal{J}$-class containing an idempotent `e` is von Neumann
regular. -/
theorem IsStableJClass.isVonNeumannRegularElem_of_mem {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) {u : S} (hu : u ∈ greenJClass e.val) :
    IsVonNeumannRegularElem u :=
  e.isIdempotent.isVonNeumannRegularElem.of_greenD
    (hD.greenD_of_mem (GreenJ.refl e.val) hu)
/-- The relation $\nu_N = S^1 (N \times N) S^1 \cap (J_e \times J_e)$ on a semigroup $S$ associated
to an idempotent `e : IdempotentPoset S` and a subgroup `N` of the maximal subgroup $H_e$. -/
def nuRel (e : IdempotentPoset S) (N : Subgroup (IdempotentPoset.MaximalSubgroup e))
    (u v : S) : Prop :=
  u ∈ greenJClass e.val ∧ v ∈ greenJClass e.val ∧
    ∃ x y : IdempotentPoset.MaximalSubgroup e, x ∈ N ∧ y ∈ N ∧
      ∃ a b : WithOne S,
        mulWithOneRight (mulWithOneLeft a x.val) b = u ∧
        mulWithOneRight (mulWithOneLeft a y.val) b = v
/-- Definitional unfolding of `Semigroup.nuRel`. -/
lemma nuRel_def (e : IdempotentPoset S) (N : Subgroup (IdempotentPoset.MaximalSubgroup e))
    (u v : S) :
    nuRel e N u v =
      (u ∈ greenJClass e.val ∧ v ∈ greenJClass e.val ∧
        ∃ x y : IdempotentPoset.MaximalSubgroup e, x ∈ N ∧ y ∈ N ∧
          ∃ a b : WithOne S,
            mulWithOneRight (mulWithOneLeft a x.val) b = u ∧
            mulWithOneRight (mulWithOneLeft a y.val) b = v) := by rfl
/-- Characterization of `Semigroup.nuRel` via multiplication in `WithOne S`. -/
theorem nuRel_iff_coe {e : IdempotentPoset S} {N : Subgroup (IdempotentPoset.MaximalSubgroup e)}
    {u v : S} :
    nuRel e N u v ↔
      u ∈ greenJClass e.val ∧ v ∈ greenJClass e.val ∧
        ∃ x ∈ N, ∃ y ∈ N, ∃ a b : WithOne S,
          a * (x.val : WithOne S) * b = (u : WithOne S) ∧
          a * (y.val : WithOne S) * b = (v : WithOne S) := by
  rw [nuRel_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, y, hx, hy, a, b, hu, hv⟩
    exact ⟨x, hx, y, hy, a, b,
      by rw [← hu, coe_mulWithOneRight, coe_mulWithOneLeft],
      by rw [← hv, coe_mulWithOneRight, coe_mulWithOneLeft]⟩
  · rintro ⟨x, hx, y, hy, a, b, hu, hv⟩
    exact ⟨x, y, hx, hy, a, b,
      WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneLeft, hu]),
      WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneLeft, hv])⟩
/-- Monotonicity of `Semigroup.nuRel e` in the subgroup `N`. -/
theorem nuRel_mono {e : IdempotentPoset S} {N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)}
    (h : N₁ ≤ N₂) {u v : S} (hnu : nuRel e N₁ u v) : nuRel e N₂ u v := by
  rcases hnu with ⟨hu, hv, x, y, hx, hy, a, b, hxu, hyv⟩
  exact ⟨hu, hv, x, y, h hx, h hy, a, b, hxu, hyv⟩
/-- Symmetry of `Semigroup.nuRel e N`. -/
@[symm]
theorem nuRel.symm {e : IdempotentPoset S} {N : Subgroup (IdempotentPoset.MaximalSubgroup e)}
    {u v : S} (h : nuRel e N u v) : nuRel e N v u := by
  rcases h with ⟨hu, hv, x, y, hx, hy, a, b, hxu, hyv⟩
  exact ⟨hv, hu, y, x, hy, hx, a, b, hyv, hxu⟩
/-- Symmetry equivalence for `Semigroup.nuRel e N`. -/
theorem nuRel_comm {e : IdempotentPoset S} {N : Subgroup (IdempotentPoset.MaximalSubgroup e)}
    {u v : S} : nuRel e N u v ↔ nuRel e N v u :=
  ⟨nuRel.symm, nuRel.symm⟩
private lemma greenR_mulWithOneLeft {r₁ r₂ : S} (hR : GreenR r₁ r₂) (a : WithOne S) :
    GreenR (mulWithOneLeft a r₁) (mulWithOneLeft a r₂) :=
  WithOne.cases_on a hR fun s ↦ hR.mul_left s
private lemma greenL_mulWithOneRight {l₁ l₂ : S} (hL : GreenL l₁ l₂) (b : WithOne S) :
    GreenL (mulWithOneRight l₁ b) (mulWithOneRight l₂ b) :=
  WithOne.cases_on b hL fun s ↦ hL.mul_right s
/-- **Key stability propagation along $H_e$**: on a stable $\mathcal{J}$-class $J_e$, if
$a x b = u \in J_e$ and $a y b = v$ for elements $x, y \in H_e$ and $a, b \in S^1$, then
automatically $v \in J_e$ and $u \mathrel{\mathcal{H}} v$. -/
theorem IsStableJClass.mem_greenJClass_and_greenH_of_mulWithOne_eq {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) {x y : IdempotentPoset.MaximalSubgroup e}
    {a b : WithOne S} {u v : S} (hu : u ∈ greenJClass e.val)
    (hxu : a * (x.val : WithOne S) * b = (u : WithOne S))
    (hyv : a * (y.val : WithOne S) * b = (v : WithOne S)) :
    v ∈ greenJClass e.val ∧ GreenH u v := by
  have hHxy : GreenH x.val y.val := x.mem.trans y.mem.symm
  let u₁ : S := mulWithOneLeft a x.val
  let v₁ : S := mulWithOneLeft a y.val
  have hu₁_mul : mulWithOneRight u₁ b = u :=
    WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneLeft, hxu])
  have hv₁_mul : mulWithOneRight v₁ b = v :=
    WithOne.coe_inj.mp (by rw [coe_mulWithOneRight, coe_mulWithOneLeft, hyv])
  have hxJ : x.val ∈ greenJClass e.val := x.mem.greenD.greenJ
  have hyJ : y.val ∈ greenJClass e.val := y.mem.greenD.greenJ
  have hJ_xu₁ : GreenJ x.val u₁ :=
    ⟨(hxJ.trans hu.symm).1.trans ⟨1, b, by rw [one_mul, ← coe_mulWithOneRight, hu₁_mul]⟩,
      ⟨a, 1, by rw [mul_one, coe_mulWithOneLeft]⟩⟩
  have hu₁J : u₁ ∈ greenJClass e.val := hJ_xu₁.symm.trans hxJ
  have hL_xu₁ : GreenL x.val u₁ := hD.greenL_mulWithOneLeft hxJ a hJ_xu₁
  have hR_u₁v₁ : GreenR u₁ v₁ := greenR_mulWithOneLeft hHxy.greenR a
  have hv₁J : v₁ ∈ greenJClass e.val := hR_u₁v₁.symm.greenD.greenJ.trans hu₁J
  have hL_yv₁ : GreenL y.val v₁ := hD.greenL_mulWithOneLeft hyJ a (hyJ.trans hv₁J.symm)
  have hL_u₁v₁ : GreenL u₁ v₁ := hL_xu₁.symm.trans (hHxy.greenL.trans hL_yv₁)
  have hR_u₁u : GreenR u₁ u :=
    hu₁_mul ▸ hD.greenR_mulWithOneRight hu₁J b (hu₁_mul.symm ▸ hu₁J.trans hu.symm)
  have hL_uv : GreenL u v := hu₁_mul ▸ hv₁_mul ▸ greenL_mulWithOneRight hL_u₁v₁ b
  have hvJ : v ∈ greenJClass e.val := hL_uv.symm.greenD.greenJ.trans hu
  have hR_v₁v : GreenR v₁ v :=
    hv₁_mul ▸ hD.greenR_mulWithOneRight hv₁J b (hv₁_mul.symm ▸ hv₁J.trans hvJ.symm)
  exact ⟨hvJ, hL_uv, hR_u₁u.symm.trans (hR_u₁v₁.trans hR_v₁v)⟩
/-- When $J_e$ is a stable $\mathcal{J}$-class, `Semigroup.nuRel e N` is contained in Green's
$\mathcal{H}$-relation: $\nu_N \subseteq \mathcal{H}$. -/
theorem nuRel_sub_greenH {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    {N : Subgroup (IdempotentPoset.MaximalSubgroup e)} {u v : S} (h : nuRel e N u v) :
    GreenH u v := by
  rcases nuRel_iff_coe.mp h with ⟨hu, _, x, _, y, _, a, b, hxu, hyv⟩
  exact (hD.mem_greenJClass_and_greenH_of_mulWithOne_eq hu hxu hyv).2
private lemma mem_greenHClass_of_idem_sandwich {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) {p : S}
    (hl : e.val * p = p) (hr : p * e.val = p) (hJLE : GreenJLE e.val p) :
    p ∈ greenHClass e.val := by
  have hJp : GreenJ e.val p := ⟨hJLE, ⟨p, 1, by rw [mul_one, ← WithOne.coe_mul, hr]⟩⟩
  have heJ : e.val ∈ greenJClass e.val := GreenJ.refl e.val
  have hL : GreenL e.val p := hr ▸ (hD.2 heJ).1 (hr.symm ▸ hJp)
  have hR : GreenR e.val p := hl ▸ (hD.2 heJ).2 (hl.symm ▸ hJp)
  exact ⟨hL.symm, hR.symm⟩
/-- On the maximal subgroup $H_e$ of a stable $\mathcal{J}$-class $J_e$, for any normal subgroup
$N \trianglelefteq H_e$ and $g_1, g_2 \in H_e$, $(g_1, g_2) \in \nu_N \iff g_1^{-1} g_2 \in N$. -/
theorem nuRel_maximalSubgroup_iff {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val))
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [hN : N.Normal]
    (g₁ g₂ : IdempotentPoset.MaximalSubgroup e) :
    nuRel e N g₁.val g₂.val ↔ g₁⁻¹ * g₂ ∈ N := by
  refine ⟨fun h ↦ ?_, fun hmem ↦ ?_⟩
  · rcases nuRel_iff_coe.mp h with ⟨_, _, x, hx, y, hy, a, b, hxu, hyv⟩
    let p₀ : S := e.val * mulWithOneLeft a e.val
    let q₀ : S := mulWithOneRight e.val b * e.val
    have hprod : ∀ z w : IdempotentPoset.MaximalSubgroup e,
        a * (z.val : WithOne S) * b = (w.val : WithOne S) → p₀ * z.val * q₀ = w.val := by
      intro z w hzw
      have hz₁ : e.val * z.val = z.val := e.isIdempotent.mul_eq_right_of_greenRLE z.mem.greenR.1
      have hz₂ : z.val * e.val = z.val := e.isIdempotent.mul_eq_left_of_greenLLE z.mem.greenL.1
      have hw₁ : e.val * w.val = w.val := e.isIdempotent.mul_eq_right_of_greenRLE w.mem.greenR.1
      have hw₂ : w.val * e.val = w.val := e.isIdempotent.mul_eq_left_of_greenLLE w.mem.greenL.1
      refine WithOne.coe_inj.mp ?_
      calc ((p₀ * z.val * q₀ : S) : WithOne S)
          = (e.val : WithOne S) * (a * ((e.val * z.val * e.val : S) : WithOne S) * b) *
              (e.val : WithOne S) := by
            simp only [p₀, q₀, WithOne.coe_mul, coe_mulWithOneLeft, coe_mulWithOneRight, mul_assoc]
        _ = (w.val : WithOne S) := by
            rw [hz₁, hz₂, hzw, ← WithOne.coe_mul, hw₁, ← WithOne.coe_mul, hw₂]
    have hp_eq : p₀ * x.val * q₀ = g₁.val := hprod x g₁ hxu
    have hq_eq : p₀ * y.val * q₀ = g₂.val := hprod y g₂ hyv
    have hpH : p₀ ∈ greenHClass e.val := mem_greenHClass_of_idem_sandwich hD
      (by simp only [p₀, ← mul_assoc, e.isIdempotent.eq])
      (WithOne.coe_inj.mp (by
        simp only [p₀, WithOne.coe_mul, coe_mulWithOneLeft, mul_assoc,
          ← WithOne.coe_mul e.val e.val, e.isIdempotent.eq]))
      (g₁.mem.greenD.greenJ.2.trans ⟨1, WithOne.coe (x.val * q₀),
        by rw [one_mul, ← WithOne.coe_mul, ← mul_assoc, hp_eq]⟩)
    have hqH : q₀ ∈ greenHClass e.val := mem_greenHClass_of_idem_sandwich hD
      (WithOne.coe_inj.mp (by
        simp only [q₀, WithOne.coe_mul, coe_mulWithOneRight, ← mul_assoc,
          ← WithOne.coe_mul e.val e.val, e.isIdempotent.eq]))
      (by simp only [q₀, mul_assoc, e.isIdempotent.eq])
      (g₁.mem.greenD.greenJ.2.trans ⟨WithOne.coe (p₀ * x.val), 1,
        by rw [mul_one, ← WithOne.coe_mul, hp_eq]⟩)
    let P : IdempotentPoset.MaximalSubgroup e := ⟨p₀, hpH⟩
    let Q : IdempotentPoset.MaximalSubgroup e := ⟨q₀, hqH⟩
    have hg₁ : P * x * Q = g₁ := IdempotentPoset.MaximalSubgroup.ext hp_eq
    have hg₂ : P * y * Q = g₂ := IdempotentPoset.MaximalSubgroup.ext hq_eq
    have hconj : g₁⁻¹ * g₂ = Q⁻¹ * (x⁻¹ * y) * (Q⁻¹)⁻¹ := by
      rw [← hg₁, ← hg₂, inv_inv]
      calc (P * x * Q)⁻¹ * (P * y * Q)
          = Q⁻¹ * (x⁻¹ * (P⁻¹ * (P * (y * Q)))) := by simp only [mul_inv_rev, mul_assoc]
        _ = Q⁻¹ * (x⁻¹ * y) * Q := by rw [inv_mul_cancel_left, mul_assoc, mul_assoc]
    rw [hconj]
    exact hN.conj_mem (x⁻¹ * y) (N.mul_mem (N.inv_mem hx) hy) Q⁻¹
  · refine nuRel_iff_coe.mpr ⟨g₁.mem.greenD.greenJ, g₂.mem.greenD.greenJ,
      1, N.one_mem, g₁⁻¹ * g₂, hmem, WithOne.coe g₁.val, 1, ?_, ?_⟩
    · rw [mul_one, ← WithOne.coe_mul]
      exact congrArg WithOne.coe (congrArg IdempotentPoset.MaximalSubgroup.val (mul_one g₁))
    · rw [mul_one, ← WithOne.coe_mul]
      exact congrArg WithOne.coe
        (congrArg IdempotentPoset.MaximalSubgroup.val (mul_inv_cancel_left g₁ g₂))
/-- Specialization of `Semigroup.nuRel_maximalSubgroup_iff` at $e$: for $g \in H_e$ and
$N \trianglelefteq H_e$, $(e, g) \in \nu_N \iff g \in N$. -/
theorem nuRel_idempotent_iff {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val))
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal]
    (g : IdempotentPoset.MaximalSubgroup e) :
    nuRel e N e.val g.val ↔ g ∈ N := by
  simpa only [inv_one, one_mul, IdempotentPoset.MaximalSubgroup.val_one] using
    nuRel_maximalSubgroup_iff hD N (1 : IdempotentPoset.MaximalSubgroup e) g
private lemma exists_mutual_pair_of_greenD_idem (e f : IdempotentPoset S)
    (hD : GreenD e.val f.val) :
    ∃ c d : S, c * d = e.val ∧ d * c = f.val ∧ c * d * c = c ∧ d * c * d = d := by
  obtain ⟨c, hec, hcf⟩ := exists_greenL_and_greenR_iff.mp hD
  have hec_mul : e.val * c = c := e.isIdempotent.mul_eq_right_of_greenRLE hec.2
  have hcf_mul : c * f.val = c := f.isIdempotent.mul_eq_left_of_greenLLE hcf.1
  obtain ⟨u', hu'⟩ := hec.1
  let ρ := greenLClassEquiv (a := e.val) (b := c) (by rw [← WithOne.coe_mul, hec_mul]) hu'
  let dSub := ρ.symm ⟨f.val, hcf.symm⟩
  have hdc : dSub.1 * c = f.val := congrArg Subtype.val (ρ.apply_symm_apply ⟨f.val, hcf.symm⟩)
  have hd_eq : WithOne.coe dSub.1 = WithOne.coe f.val * u' := coe_mulWithOneRight f.val u'
  have hcd : c * dSub.1 = e.val := WithOne.coe_inj.mp (by
    rw [WithOne.coe_mul, hd_eq, ← mul_assoc, ← WithOne.coe_mul, hcf_mul, hu'])
  have hdcd : dSub.1 * c * dSub.1 = dSub.1 := by
    rw [hdc]
    exact f.isIdempotent.mul_eq_right_of_greenRLE
      ((greenR_greenLClassEquiv (by rw [← WithOne.coe_mul, hec_mul]) hu' dSub).trans
        (by rw [show (ρ dSub).1 = f.val from hdc])).1
  exact ⟨c, dSub.1, hcd, hdc, by rw [hcd, hec_mul], hdcd⟩
/-- **Egg-box coordinate characterization of $\nu_N$ on an $\mathcal{H}$-class**: for any element
$u \in J_e$ of a stable $\mathcal{J}$-class $J_e$, there exist elements $c, c', d, d' \in S$
providing mutually inverse bijections $w \mapsto c' w d'$ and $g \mapsto c g d$ between $H_u$ and
$H_e$ such that for every normal subgroup $N \trianglelefteq H_e$ and $w_1, w_2 \in H_u$,
$(w_1, w_2) \in \nu_N \iff (c' w_1 d')^{-1} (c' w_2 d') \in N$. -/
theorem exists_eggboxCoord_of_isStableJClass {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) {u : S} (hu : u ∈ greenJClass e.val) :
    ∃ c c' d d' : S,
      c * c' * c = c ∧ c' * c = e.val ∧ GreenR (c * c') u ∧
      d * d' = e.val ∧ d' * d * d' = d' ∧ GreenL (d' * d) u ∧
      (∀ w ∈ greenHClass u, c * (c' * w * d') * d = w ∧ c' * w * d' ∈ greenHClass e.val) ∧
      (∀ g : IdempotentPoset.MaximalSubgroup e,
        c * g.val * d ∈ greenHClass u ∧ c' * (c * g.val * d) * d' = g.val) ∧
      ∀ (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal]
        (w₁ w₂ : S) (_hw₁ : w₁ ∈ greenHClass u) (_hw₂ : w₂ ∈ greenHClass u)
        (hm₁ : c' * w₁ * d' ∈ greenHClass e.val) (hm₂ : c' * w₂ * d' ∈ greenHClass e.val),
        nuRel e N w₁ w₂ ↔
          (⟨c' * w₁ * d', hm₁⟩ : IdempotentPoset.MaximalSubgroup e)⁻¹ *
            ⟨c' * w₂ * d', hm₂⟩ ∈ N := by
  have huD : GreenD u e.val := hD.greenD_of_mem hu (GreenJ.refl e.val)
  have huReg : IsVonNeumannRegularElem u := hD.isVonNeumannRegularElem_of_mem hu
  obtain ⟨eR_val, heR_idem, hReR⟩ := huReg.exists_isIdempotentElem_greenR
  obtain ⟨eL_val, heL_idem, hLeL⟩ := huReg.exists_isIdempotentElem_greenL
  let eR : IdempotentPoset S := ⟨eR_val, heR_idem⟩
  let eL : IdempotentPoset S := ⟨eL_val, heL_idem⟩
  obtain ⟨c, c', hcc', hc'c, hcc'c, hc'cc'⟩ :=
    exists_mutual_pair_of_greenD_idem eR e (hReR.greenD.trans huD)
  obtain ⟨d, d', hdd', hd'd, hdd'd, hd'dd'⟩ :=
    exists_mutual_pair_of_greenD_idem e eL (huD.symm.trans hLeL.symm.greenD)
  have hec : eR.val * c = c := hcc' ▸ hcc'c
  have hec' : e.val * c' = c' := hc'c ▸ hc'cc'
  have hde : d * eL.val = d := by rw [← hd'd, ← mul_assoc, hdd'd]
  have hd'e : d' * e.val = d' := by rw [← hdd', ← mul_assoc, hd'dd']
  have hc'eR : c' * eR.val = c' := by rw [← hcc', ← mul_assoc, hc'cc']
  have heLd' : eL.val * d' = d' := hd'd ▸ hd'dd'
  have hR_c'e : GreenR c' e.val :=
    ⟨⟨c', by rw [← WithOne.coe_mul, hec']⟩, ⟨c, by rw [← WithOne.coe_mul, hc'c]⟩⟩
  have hL_d'e : GreenL d' e.val :=
    ⟨⟨d', by rw [← WithOne.coe_mul, hd'e]⟩, ⟨d, by rw [← WithOne.coe_mul, hdd']⟩⟩
  have hcoord : ∀ w ∈ greenHClass u,
      c * (c' * w * d') * d = w ∧ c' * w * d' ∈ greenHClass e.val := by
    intro w hw
    have hw_left : eR.val * w = w :=
      eR.isIdempotent.mul_eq_right_of_greenRLE (hw.greenR.trans hReR.symm).1
    have hw_right : w * eL.val = w :=
      eL.isIdempotent.mul_eq_left_of_greenLLE (hw.greenL.trans hLeL.symm).1
    have hinv : c * (c' * w * d') * d = w := by
      calc c * (c' * w * d') * d = (c * c') * w * (d' * d) := by simp only [mul_assoc]
        _ = w := by rw [hcc', hd'd, hw_left, hw_right]
    have hR₀ : GreenR (w * d') w :=
      ⟨greenRLE_mul_right w d', ⟨d, by rw [← WithOne.coe_mul, mul_assoc, hd'd, hw_right]⟩⟩
    have hR_wd' : GreenR (w * d') eR.val := hR₀.trans (hw.greenR.trans hReR.symm)
    have hR_c' : GreenR (c' * w * d') e.val := by
      rw [mul_assoc c' w d']
      exact (hR_wd'.mul_left c').trans (hc'eR.symm ▸ hR_c'e)
    have hL₀ : GreenL (c' * w) w :=
      ⟨greenLLE_mul_left c' w, ⟨c, by rw [← WithOne.coe_mul, ← mul_assoc, hcc', hw_left]⟩⟩
    have hL_c'w : GreenL (c' * w) eL.val := hL₀.trans (hw.greenL.trans hLeL.symm)
    have hL_d' : GreenL (c' * w * d') e.val :=
      (hL_c'w.mul_right d').trans (heLd'.symm ▸ hL_d'e)
    exact ⟨hinv, hL_d', hR_c'⟩
  have hback : ∀ g : IdempotentPoset.MaximalSubgroup e,
      c * g.val * d ∈ greenHClass u ∧ c' * (c * g.val * d) * d' = g.val := by
    intro g
    have hg₁ : e.val * g.val = g.val := e.isIdempotent.mul_eq_right_of_greenRLE g.mem.greenR.1
    have hg₂ : g.val * e.val = g.val := e.isIdempotent.mul_eq_left_of_greenLLE g.mem.greenL.1
    have hback_inv : c' * (c * g.val * d) * d' = g.val := by
      calc c' * (c * g.val * d) * d' = (c' * c) * g.val * (d * d') := by simp only [mul_assoc]
        _ = g.val := by rw [hc'c, hdd', hg₁, hg₂]
    have hR_inv : (c * g.val * d) * (d' * (g⁻¹).val * c') = eR.val := by
      calc (c * g.val * d) * (d' * (g⁻¹).val * c')
          = c * (g.val * (d * d') * (g⁻¹).val) * c' := by simp only [mul_assoc]
        _ = c * (g * g⁻¹).val * c' := by rw [hdd', hg₂]; rfl
        _ = eR.val := by
            rw [mul_inv_cancel, IdempotentPoset.MaximalSubgroup.val_one, ← hc'c,
              ← mul_assoc c c' c, hcc'c, hcc']
    have hL_inv : (d' * (g⁻¹).val * c') * (c * g.val * d) = eL.val := by
      calc (d' * (g⁻¹).val * c') * (c * g.val * d)
          = d' * ((g⁻¹).val * (c' * c) * g.val) * d := by simp only [mul_assoc]
        _ = d' * (g⁻¹ * g).val * d := by
            rw [hc'c, e.isIdempotent.mul_eq_left_of_greenLLE (g⁻¹).mem.greenL.1]; rfl
        _ = eL.val := by
            rw [inv_mul_cancel, IdempotentPoset.MaximalSubgroup.val_one, hd'e, hd'd]
    have hR₀ : GreenR (c * g.val * d) eR.val :=
      ⟨⟨WithOne.coe (c * g.val * d), by
          rw [← WithOne.coe_mul, ← mul_assoc, ← mul_assoc, hec]⟩,
        ⟨WithOne.coe (d' * (g⁻¹).val * c'), by rw [← WithOne.coe_mul, hR_inv]⟩⟩
    have hL₀ : GreenL (c * g.val * d) eL.val :=
      ⟨⟨WithOne.coe (c * g.val * d), by rw [← WithOne.coe_mul, mul_assoc, hde]⟩,
        ⟨WithOne.coe (d' * (g⁻¹).val * c'), by rw [← WithOne.coe_mul, hL_inv]⟩⟩
    exact ⟨⟨hL₀.trans hLeL, hR₀.trans hReR⟩, hback_inv⟩
  refine ⟨c, c', d, d', hcc'c, hc'c, hcc'.symm ▸ hReR, hdd', hd'dd', hd'd.symm ▸ hLeL,
    hcoord, hback, ?_⟩
  intro N _ w₁ w₂ hw₁ hw₂ hm₁ hm₂
  rw [← nuRel_maximalSubgroup_iff hD N ⟨c' * w₁ * d', hm₁⟩ ⟨c' * w₂ * d', hm₂⟩]
  constructor
  · intro hw
    rcases nuRel_iff_coe.mp hw with ⟨_, _, x, hx, y, hy, a, b, hxw₁, hyw₂⟩
    refine nuRel_iff_coe.mpr ⟨hm₁.greenD.greenJ, hm₂.greenD.greenJ, x, hx, y, hy,
      WithOne.coe c' * a, b * WithOne.coe d', ?_, ?_⟩
    · simp only [WithOne.coe_mul, mul_assoc]
      simpa only [mul_assoc] using
        congrArg (fun z : WithOne S ↦ WithOne.coe c' * z * WithOne.coe d') hxw₁
    · simp only [WithOne.coe_mul, mul_assoc]
      simpa only [mul_assoc] using
        congrArg (fun z : WithOne S ↦ WithOne.coe c' * z * WithOne.coe d') hyw₂
  · intro hc'
    rcases nuRel_iff_coe.mp hc' with ⟨_, _, x, hx, y, hy, a, b, hxw₁, hyw₂⟩
    refine nuRel_iff_coe.mpr ⟨hw₁.greenD.greenJ.trans hu, hw₂.greenD.greenJ.trans hu,
      x, hx, y, hy, WithOne.coe c * a, b * WithOne.coe d, ?_, ?_⟩
    · rw [← (hcoord w₁ hw₁).1]
      simp only [WithOne.coe_mul, mul_assoc] at hxw₁ ⊢
      simpa only [mul_assoc] using
        congrArg (fun z : WithOne S ↦ WithOne.coe c * z * WithOne.coe d) hxw₁
    · rw [← (hcoord w₂ hw₂).1]
      simp only [WithOne.coe_mul, mul_assoc] at hyw₂ ⊢
      simpa only [mul_assoc] using
        congrArg (fun z : WithOne S ↦ WithOne.coe c * z * WithOne.coe d) hyw₂
/-- Reflexivity of `Semigroup.nuRel e N` on `greenJClass e.val` when $J_e$ is stable. -/
theorem nuRel_refl_of_mem {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) {u : S} (hu : u ∈ greenJClass e.val) :
    nuRel e N u u := by
  obtain ⟨c, c', d, d', -, -, -, -, -, -, hcoord, -, -⟩ :=
    exists_eggboxCoord_of_isStableJClass hD hu
  obtain ⟨hinv, hm⟩ := hcoord u (mem_greenHClass_self u)
  let g : IdempotentPoset.MaximalSubgroup e := ⟨c' * u * d', hm⟩
  have hmul : (c * g.val) * e.val * d = u := by
    calc (c * g.val) * e.val * d = c * (g.val * e.val) * d := by simp only [mul_assoc]
      _ = u := by rw [e.isIdempotent.mul_eq_left_of_greenLLE g.mem.greenL.1, hinv]
  refine nuRel_iff_coe.mpr ⟨hu, hu, 1, N.one_mem, 1, N.one_mem,
    WithOne.coe (c * g.val), WithOne.coe d, ?_, ?_⟩ <;>
  · rw [← WithOne.coe_mul, ← WithOne.coe_mul, IdempotentPoset.MaximalSubgroup.val_one, hmul]
/-- Transitivity of `Semigroup.nuRel e N` when $J_e$ is stable and $N \trianglelefteq H_e$ is
normal. -/
theorem nuRel.trans {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    {N : Subgroup (IdempotentPoset.MaximalSubgroup e)} [N.Normal] {u v w : S}
    (huv : nuRel e N u v) (hvw : nuRel e N v w) : nuRel e N u w := by
  have hHuv : GreenH u v := nuRel_sub_greenH hD huv
  have hHvw : GreenH v w := nuRel_sub_greenH hD hvw
  obtain ⟨_, c', _, d', -, -, -, -, -, -, hcoord, -, hiff⟩ :=
    exists_eggboxCoord_of_isStableJClass hD huv.1
  have hvH : v ∈ greenHClass u := hHuv.symm
  have hwH : w ∈ greenHClass u := (hHuv.trans hHvw).symm
  have hmu := (hcoord u (mem_greenHClass_self u)).2
  have hmv := (hcoord v hvH).2
  have hmw := (hcoord w hwH).2
  have h₁ := (hiff N u v (mem_greenHClass_self u) hvH hmu hmv).mp huv
  have h₂ := (hiff N v w hvH hwH hmv hmw).mp hvw
  refine (hiff N u w (mem_greenHClass_self u) hwH hmu hmw).mpr ?_
  have hmul := N.mul_mem h₁ h₂
  rwa [mul_assoc, mul_inv_cancel_left] at hmul
/-- Order reflection and monotonicity for `Semigroup.nuRel e`: for normal subgroups
$N_1, N_2 \trianglelefteq H_e$ on a stable $\mathcal{J}$-class $J_e$,
$\nu_{N_1} \le \nu_{N_2} \iff N_1 \le N_2$. -/
theorem nuRel_le_nuRel_iff {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    {N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)} [N₁.Normal] [N₂.Normal] :
    nuRel e N₁ ≤ nuRel e N₂ ↔ N₁ ≤ N₂ :=
  ⟨fun h g hg ↦
      (nuRel_idempotent_iff hD N₂ g).mp (h e.val g.val ((nuRel_idempotent_iff hD N₁ g).mpr hg)),
    fun h _ _ hnu ↦ nuRel_mono h hnu⟩
/-- At the trivial subgroup `⊥`, `Semigroup.nuRel e ⊥` is equality restricted to $J_e$. -/
theorem nuRel_bot {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    {u v : S} : nuRel e ⊥ u v ↔ u ∈ greenJClass e.val ∧ u = v := by
  refine ⟨fun h ↦ ⟨h.1, ?_⟩, fun ⟨hu, rfl⟩ ↦ nuRel_refl_of_mem hD ⊥ hu⟩
  have hvH : v ∈ greenHClass u := (nuRel_sub_greenH hD h).symm
  obtain ⟨c, c', d, d', -, -, -, -, -, -, hcoord, -, hiff⟩ :=
    exists_eggboxCoord_of_isStableJClass hD h.1
  have hmu := (hcoord u (mem_greenHClass_self u)).2
  have hmv := (hcoord v hvH).2
  have hbot : (⟨c' * u * d', hmu⟩ : IdempotentPoset.MaximalSubgroup e)⁻¹ *
      ⟨c' * v * d', hmv⟩ = 1 :=
    Subgroup.mem_bot.mp ((hiff ⊥ u v (mem_greenHClass_self u) hvH hmu hmv).mp h)
  have hEq : c' * u * d' = c' * v * d' :=
    congrArg IdempotentPoset.MaximalSubgroup.val (inv_mul_eq_one.mp hbot)
  rw [← (hcoord u (mem_greenHClass_self u)).1, ← (hcoord v hvH).1, hEq]
/-- At the full maximal subgroup `⊤`, `Semigroup.nuRel e ⊤` is $\mathcal{H}|_{J_e}$. -/
theorem nuRel_top {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    {u v : S} : nuRel e ⊤ u v ↔ u ∈ greenJClass e.val ∧ v ∈ greenJClass e.val ∧ GreenH u v := by
  refine ⟨fun h ↦ ⟨h.1, h.2.1, nuRel_sub_greenH hD h⟩, fun ⟨hu, _, hH⟩ ↦ ?_⟩
  obtain ⟨_, c', _, d', -, -, -, -, -, -, hcoord, -, hiff⟩ :=
    exists_eggboxCoord_of_isStableJClass hD hu
  exact (hiff ⊤ u v (mem_greenHClass_self u) hH.symm
    (hcoord u (mem_greenHClass_self u)).2 (hcoord v hH.symm).2).mpr (Subgroup.mem_top _)
/-- Binary meet preservation for `Semigroup.nuRel e` on normal subgroups of $H_e$. -/
theorem nuRel_inf {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    (N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N₁.Normal] [N₂.Normal]
    {u v : S} : nuRel e (N₁ ⊓ N₂) u v ↔ nuRel e N₁ u v ∧ nuRel e N₂ u v := by
  refine ⟨fun h ↦ ⟨nuRel_mono inf_le_left h, nuRel_mono inf_le_right h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  have hvH : v ∈ greenHClass u := (nuRel_sub_greenH hD h₁).symm
  obtain ⟨_, c', _, d', -, -, -, -, -, -, hcoord, -, hiff⟩ :=
    exists_eggboxCoord_of_isStableJClass hD h₁.1
  have hmu := (hcoord u (mem_greenHClass_self u)).2
  have hmv := (hcoord v hvH).2
  exact (hiff (N₁ ⊓ N₂) u v (mem_greenHClass_self u) hvH hmu hmv).mpr
    ⟨(hiff N₁ u v (mem_greenHClass_self u) hvH hmu hmv).mp h₁,
      (hiff N₂ u v (mem_greenHClass_self u) hvH hmu hmv).mp h₂⟩
/-- Binary join factorization for `Semigroup.nuRel e` on normal subgroups
$N_1, N_2 \trianglelefteq H_e$: $(u, v) \in \nu_{N_1 \sqcup N_2}$ if and only if
$(u, w) \in \nu_{N_1}$ and $(w, v) \in \nu_{N_2}$ for some $w \in S$. -/
theorem nuRel_sup {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val))
    (N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N₁.Normal] [N₂.Normal]
    {u v : S} : nuRel e (N₁ ⊔ N₂) u v ↔ ∃ w : S, nuRel e N₁ u w ∧ nuRel e N₂ w v := by
  refine ⟨fun h ↦ ?_, fun ⟨w, h₁, h₂⟩ ↦
    (nuRel_mono le_sup_left h₁).trans hD (nuRel_mono le_sup_right h₂)⟩
  have hvH : v ∈ greenHClass u := (nuRel_sub_greenH hD h).symm
  obtain ⟨c, c', d, d', -, -, -, -, -, -, hcoord, hback, hiff⟩ :=
    exists_eggboxCoord_of_isStableJClass hD h.1
  have hmu := (hcoord u (mem_greenHClass_self u)).2
  have hmv := (hcoord v hvH).2
  let gu : IdempotentPoset.MaximalSubgroup e := ⟨c' * u * d', hmu⟩
  let gv : IdempotentPoset.MaximalSubgroup e := ⟨c' * v * d', hmv⟩
  have hmem : gu⁻¹ * gv ∈ N₁ ⊔ N₂ :=
    (hiff (N₁ ⊔ N₂) u v (mem_greenHClass_self u) hvH hmu hmv).mp h
  obtain ⟨n₁, hn₁, n₂, hn₂, hn₁₂⟩ := Subgroup.mem_sup_of_normal_left.mp hmem
  let gw : IdempotentPoset.MaximalSubgroup e := gu * n₁
  let w : S := c * gw.val * d
  obtain ⟨hwH, hw_inv⟩ := hback gw
  have hmw : c' * w * d' ∈ greenHClass e.val := hw_inv.symm ▸ gw.mem
  have hgw_eq : (⟨c' * w * d', hmw⟩ : IdempotentPoset.MaximalSubgroup e) = gw :=
    IdempotentPoset.MaximalSubgroup.ext hw_inv
  refine ⟨w, (hiff N₁ u w (mem_greenHClass_self u) hwH hmu hmw).mpr ?_,
    (hiff N₂ w v hwH hvH hmw hmv).mpr ?_⟩
  · rw [hgw_eq]
    change gu⁻¹ * (gu * n₁) ∈ N₁
    rwa [inv_mul_cancel_left]
  · rw [hgw_eq]
    change gw⁻¹ * gv ∈ N₂
    have hcalc : gw⁻¹ * gv = n₂ := by
      calc gw⁻¹ * gv = n₁⁻¹ * (gu⁻¹ * gv) := by simp only [gw, mul_inv_rev, mul_assoc]
        _ = n₂ := by rw [← hn₁₂, inv_mul_cancel_left]
    rwa [hcalc]
/-- **Independence of group $\mathcal{H}$-class**: for any two $\mathcal{D}$-related idempotents
`e₁ e₂ : IdempotentPoset S` and any normal subgroup $N_1 \trianglelefteq H_{e_1}$, there exists a
normal subgroup $N_2 \trianglelefteq H_{e_2}$ such that `nuRel e₁ N₁ = nuRel e₂ N₂`. -/
theorem exists_normal_nuRel_eq_of_greenD {e₁ e₂ : IdempotentPoset S} (hD : GreenD e₁.val e₂.val)
    (N₁ : Subgroup (IdempotentPoset.MaximalSubgroup e₁)) [N₁.Normal] :
    ∃ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e₂),
      N₂.Normal ∧ nuRel e₁ N₁ = nuRel e₂ N₂ := by
  obtain ⟨c, d, hcd, hdc, hcdc, hdcd⟩ := exists_mutual_pair_of_greenD_idem e₁ e₂ hD
  let φ : IdempotentPoset.MaximalSubgroup e₁ ≃* IdempotentPoset.MaximalSubgroup e₂ :=
    IdempotentPoset.maximalSubgroupConjEquiv hcd hdc hcdc hdcd
  let N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e₂) := N₁.comap φ.symm.toMonoidHom
  have hN₂ : N₂.Normal := Subgroup.normal_comap φ.symm.toMonoidHom
  have hJ : greenJClass e₁.val = greenJClass e₂.val :=
    Set.ext fun _ ↦ ⟨fun hx ↦ hx.trans hD.greenJ, fun hx ↦ hx.trans hD.symm.greenJ⟩
  refine ⟨N₂, hN₂, funext fun u ↦ funext fun v ↦ propext ?_⟩
  rw [nuRel_iff_coe, nuRel_iff_coe, hJ]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨x, hx, y, hy, a, b, hxu, hyv⟩
    refine ⟨φ x, by simpa only [N₂, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using hx,
      φ y, by simpa only [N₂, Subgroup.mem_comap, MulEquiv.coe_toMonoidHom,
        MulEquiv.symm_apply_apply] using hy,
      a * WithOne.coe c, WithOne.coe d * b, ?_, ?_⟩
    · have hcx : c * (φ x).val * d = x.val :=
        congrArg IdempotentPoset.MaximalSubgroup.val (φ.symm_apply_apply x)
      calc a * WithOne.coe c * WithOne.coe (φ x).val * (WithOne.coe d * b)
          = a * ((c * (φ x).val * d : S) : WithOne S) * b := by
            simp only [WithOne.coe_mul, mul_assoc]
        _ = (u : WithOne S) := by rw [hcx, hxu]
    · have hcy : c * (φ y).val * d = y.val :=
        congrArg IdempotentPoset.MaximalSubgroup.val (φ.symm_apply_apply y)
      calc a * WithOne.coe c * WithOne.coe (φ y).val * (WithOne.coe d * b)
          = a * ((c * (φ y).val * d : S) : WithOne S) * b := by
            simp only [WithOne.coe_mul, mul_assoc]
        _ = (v : WithOne S) := by rw [hcy, hyv]
  · rintro ⟨x', hx', y', hy', a', b', hx'u, hy'v⟩
    refine ⟨φ.symm x', hx', φ.symm y', hy', a' * WithOne.coe d, WithOne.coe c * b', ?_, ?_⟩
    · have hdx : d * (φ.symm x').val * c = x'.val :=
        congrArg IdempotentPoset.MaximalSubgroup.val (φ.apply_symm_apply x')
      calc a' * WithOne.coe d * WithOne.coe (φ.symm x').val * (WithOne.coe c * b')
          = a' * ((d * (φ.symm x').val * c : S) : WithOne S) * b' := by
            simp only [WithOne.coe_mul, mul_assoc]
        _ = (u : WithOne S) := by rw [hdx, hx'u]
    · have hdy : d * (φ.symm y').val * c = y'.val :=
        congrArg IdempotentPoset.MaximalSubgroup.val (φ.apply_symm_apply y')
      calc a' * WithOne.coe d * WithOne.coe (φ.symm y').val * (WithOne.coe c * b')
          = a' * ((d * (φ.symm y').val * c : S) : WithOne S) * b' := by
            simp only [WithOne.coe_mul, mul_assoc]
        _ = (v : WithOne S) := by rw [hdy, hy'v]
/-- Version of `Semigroup.exists_normal_nuRel_eq_of_greenD` for $\mathcal{J}$-related idempotents
in a stable $\mathcal{J}$-class. -/
theorem exists_normal_nuRel_eq_of_greenJ {e₁ e₂ : IdempotentPoset S}
    (hSt : IsStableJClass (greenJClass e₁.val)) (hJ : GreenJ e₁.val e₂.val)
    (N₁ : Subgroup (IdempotentPoset.MaximalSubgroup e₁)) [N₁.Normal] :
    ∃ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e₂),
      N₂.Normal ∧ nuRel e₁ N₁ = nuRel e₂ N₂ :=
  exists_normal_nuRel_eq_of_greenD (hSt.greenD_of_mem (GreenJ.refl e₁.val) hJ.symm) N₁

/-! ### 4. Ideal-Normal Congruences $R_{I, N}$ and Congruence Traces on $H_e$ -/

/-- If $x_0 \notin I$ for a two-sided ideal $I \subseteq S$, then the entire $\mathcal{J}$-class
`greenJClass x₀` is disjoint from $I$. -/
theorem disjoint_greenJClass_of_notMem_isTwoSidedIdeal {I : Set S} (hI : IsTwoSidedIdeal I)
    {x₀ : S} (hx₀ : x₀ ∉ I) : Disjoint (greenJClass x₀) I :=
  Set.disjoint_left.mpr fun _ hxJ hxI ↦
    hx₀ (hI.twoSidedPrincipalIdeal_subset hxI hxJ.2)
/-- **The ideal-normal congruence $R_{I, N}$**: given a two-sided ideal $I \subseteq S$, a stable
$\mathcal{J}$-class $J_e$ disjoint from $I$ that is $\le_{\mathcal{J}}$-minimal in $S \setminus I$,
and a normal subgroup $N \trianglelefteq H_e$, the relation $(I \times I) \cup \nu_N \cup \Delta_S$
is a multiplicative congruence on $S$. -/
def idealNormalCon {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] : Con S := by
  have hDisj : ∀ ⦃z : S⦄, z ∈ greenJClass e.val → z ∉ I :=
    fun z hz ↦ Set.disjoint_left.mp (disjoint_greenJClass_of_notMem_isTwoSidedIdeal hI hdisj) hz
  let rel : S → S → Prop := fun x y ↦ (x ∈ I ∧ y ∈ I) ∨ nuRel e N x y ∨ x = y
  have hsymm : ∀ {x y : S}, rel x y → rel y x := by
    rintro x y (⟨hx, hy⟩ | hnu | rfl)
    · exact Or.inl ⟨hy, hx⟩
    · exact Or.inr (Or.inl hnu.symm)
    · exact Or.inr (Or.inr rfl)
  have htrans : ∀ {x y z : S}, rel x y → rel y z → rel x z := by
    rintro x y z (⟨hx, hy⟩ | hxy | rfl) hyz
    · rcases hyz with ⟨_, hz⟩ | hyz | rfl
      · exact Or.inl ⟨hx, hz⟩
      · exact (hDisj hyz.1 hy).elim
      · exact Or.inl ⟨hx, hy⟩
    · rcases hyz with ⟨hy, _⟩ | hyz | rfl
      · exact (hDisj hxy.2.1 hy).elim
      · exact Or.inr (Or.inl (hxy.trans hD hyz))
      · exact Or.inr (Or.inl hxy)
    · exact hyz
  have hmul_left : ∀ (s : S) {x y : S}, rel x y → rel (s * x) (s * y) := by
    rintro s x y (⟨hx, hy⟩ | hnu | rfl)
    · exact Or.inl ⟨hI.mul_left s hx, hI.mul_left s hy⟩
    · rcases nuRel_iff_coe.mp hnu with ⟨hxJ, hyJ, g₁, hg₁, g₂, hg₂, a, b, hxg₁, hyg₂⟩
      have hsx : (WithOne.coe s * a) * (g₁.val : WithOne S) * b = ((s * x : S) : WithOne S) := by
        rw [WithOne.coe_mul, mul_assoc (WithOne.coe s) a, mul_assoc (WithOne.coe s), hxg₁]
      have hsy : (WithOne.coe s * a) * (g₂.val : WithOne S) * b = ((s * y : S) : WithOne S) := by
        rw [WithOne.coe_mul, mul_assoc (WithOne.coe s) a, mul_assoc (WithOne.coe s), hyg₂]
      rcases hmin (s * x) ((greenJLE_mul_left s x).trans hxJ.1) with hsxJ | hsxI
      · have hsyJ := (hD.mem_greenJClass_and_greenH_of_mulWithOne_eq hsxJ hsx hsy).1
        exact Or.inr (Or.inl (nuRel_iff_coe.mpr ⟨hsxJ, hsyJ, g₁, hg₁, g₂, hg₂, _, _, hsx, hsy⟩))
      · rcases hmin (s * y) ((greenJLE_mul_left s y).trans hyJ.1) with hsyJ | hsyI
        · exact (hDisj (hD.mem_greenJClass_and_greenH_of_mulWithOne_eq hsyJ hsy hsx).1 hsxI).elim
        · exact Or.inl ⟨hsxI, hsyI⟩
    · exact Or.inr (Or.inr rfl)
  have hmul_right : ∀ {x y : S} (s : S), rel x y → rel (x * s) (y * s) := by
    rintro x y s (⟨hx, hy⟩ | hnu | rfl)
    · exact Or.inl ⟨hI.mul_right hx s, hI.mul_right hy s⟩
    · rcases nuRel_iff_coe.mp hnu with ⟨hxJ, hyJ, g₁, hg₁, g₂, hg₂, a, b, hxg₁, hyg₂⟩
      have hxs : a * (g₁.val : WithOne S) * (b * WithOne.coe s) = ((x * s : S) : WithOne S) := by
        rw [WithOne.coe_mul, ← mul_assoc _ b, hxg₁]
      have hys : a * (g₂.val : WithOne S) * (b * WithOne.coe s) = ((y * s : S) : WithOne S) := by
        rw [WithOne.coe_mul, ← mul_assoc _ b, hyg₂]
      rcases hmin (x * s) ((greenJLE_mul_right x s).trans hxJ.1) with hxsJ | hxsI
      · have hysJ := (hD.mem_greenJClass_and_greenH_of_mulWithOne_eq hxsJ hxs hys).1
        exact Or.inr (Or.inl (nuRel_iff_coe.mpr ⟨hxsJ, hysJ, g₁, hg₁, g₂, hg₂, _, _, hxs, hys⟩))
      · rcases hmin (y * s) ((greenJLE_mul_right y s).trans hyJ.1) with hysJ | hysI
        · exact (hDisj (hD.mem_greenJClass_and_greenH_of_mulWithOne_eq hysJ hys hxs).1 hxsI).elim
        · exact Or.inl ⟨hxsI, hysI⟩
    · exact Or.inr (Or.inr rfl)
  exact
    { r := rel
      iseqv := ⟨fun _ ↦ Or.inr (Or.inr rfl), hsymm, htrans⟩
      mul' := @fun _ x y _ h₁ h₂ ↦ htrans (hmul_right y h₁) (hmul_left x h₂) }
/-- Definitional relation of `Semigroup.idealNormalCon`. -/
lemma idealNormalCon_def {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] (x y : S) :
    idealNormalCon hI hD hdisj hmin N x y = ((x ∈ I ∧ y ∈ I) ∨ nuRel e N x y ∨ x = y) := by rfl
/-- Pointwise characterization of `Semigroup.idealNormalCon`. -/
@[simp, grind =]
theorem idealNormalCon_iff {I : Set S} {hI : IsTwoSidedIdeal I} {e : IdempotentPoset S}
    {hD : IsStableJClass (greenJClass e.val)} {hdisj : e.val ∉ I}
    {hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I}
    {N : Subgroup (IdempotentPoset.MaximalSubgroup e)} [N.Normal] {x y : S} :
    idealNormalCon hI hD hdisj hmin N x y ↔ (x ∈ I ∧ y ∈ I) ∨ nuRel e N x y ∨ x = y := by rfl
/-- At `N = ⊥`, `Semigroup.idealNormalCon` equals the Rees congruence `Semigroup.reesCon hI`. -/
@[simp]
theorem idealNormalCon_bot_eq_reesCon {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I) :
    idealNormalCon hI hD hdisj hmin ⊥ = reesCon hI := by
  ext x y
  rw [idealNormalCon_iff, reesCon_iff, nuRel_bot hD]
  tauto
/-- Monotonicity of `Semigroup.idealNormalCon` with respect to `N`. -/
theorem idealNormalCon_mono {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    {N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)} [N₁.Normal] [N₂.Normal]
    (h : N₁ ≤ N₂) :
    idealNormalCon hI hD hdisj hmin N₁ ≤ idealNormalCon hI hD hdisj hmin N₂ := by
  rintro x y (hxy | hnu | rfl)
  · exact Or.inl hxy
  · exact Or.inr (Or.inl (nuRel_mono h hnu))
  · exact Or.inr (Or.inr rfl)
/-- Order-embedding equivalence for `Semigroup.idealNormalCon`:
$R_{I, N_1} \le R_{I, N_2} \iff N_1 \le N_2$. -/
@[simp]
theorem idealNormalCon_le_iff {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N₁.Normal] [N₂.Normal] :
    idealNormalCon hI hD hdisj hmin N₁ ≤ idealNormalCon hI hD hdisj hmin N₂ ↔ N₁ ≤ N₂ := by
  refine ⟨fun hle g hg ↦ ?_, idealNormalCon_mono hI hD hdisj hmin⟩
  have hrel : idealNormalCon hI hD hdisj hmin N₂ e.val g.val :=
    hle (Or.inr (Or.inl ((nuRel_idempotent_iff hD N₁ g).mpr hg)))
  rcases idealNormalCon_iff.mp hrel with ⟨heI, _⟩ | hnu | heq
  · exact (hdisj heI).elim
  · exact (nuRel_idempotent_iff hD N₂ g).mp hnu
  · have hg1 : g = 1 := IdempotentPoset.MaximalSubgroup.ext heq.symm
    exact hg1 ▸ N₂.one_mem
/-- Order embedding `{N : Subgroup (IdempotentPoset.MaximalSubgroup e) // N.Normal} ↪o Con S`
sending each normal subgroup $N \trianglelefteq H_e$ to $R_{I, N}$. -/
def idealNormalConOrderEmbedding {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I) :
    {N : Subgroup (IdempotentPoset.MaximalSubgroup e) // N.Normal} ↪o Con S where
  toFun N := @idealNormalCon S _ I hI e hD hdisj hmin N.1 N.2
  inj' N₁ N₂ hEq := Subtype.ext <| le_antisymm
    ((@idealNormalCon_le_iff S _ I hI e hD hdisj hmin N₁.1 N₂.1 N₁.2 N₂.2).mp hEq.le)
    ((@idealNormalCon_le_iff S _ I hI e hD hdisj hmin N₂.1 N₁.1 N₂.2 N₁.2).mp hEq.ge)
  map_rel_iff' {N₁ N₂} :=
    @idealNormalCon_le_iff S _ I hI e hD hdisj hmin N₁.1 N₂.1 N₁.2 N₂.2
/-- Evaluation of `Semigroup.idealNormalConOrderEmbedding`. -/
@[simp, grind =]
theorem idealNormalConOrderEmbedding_apply {I : Set S} (hI : IsTwoSidedIdeal I)
    {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N : {N : Subgroup (IdempotentPoset.MaximalSubgroup e) // N.Normal}) :
    idealNormalConOrderEmbedding hI hD hdisj hmin N =
      @idealNormalCon S _ I hI e hD hdisj hmin N.1 N.2 := by rfl
/-- `Semigroup.idealNormalCon` preserves binary meets `⊓` of normal subgroups. -/
theorem idealNormalCon_inf {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N₁.Normal] [N₂.Normal] :
    idealNormalCon hI hD hdisj hmin (N₁ ⊓ N₂) =
      idealNormalCon hI hD hdisj hmin N₁ ⊓ idealNormalCon hI hD hdisj hmin N₂ := by
  refine le_antisymm
    (le_inf (idealNormalCon_mono hI hD hdisj hmin inf_le_left)
      (idealNormalCon_mono hI hD hdisj hmin inf_le_right)) ?_
  have hDisj : ∀ ⦃z : S⦄, z ∈ greenJClass e.val → z ∉ I :=
    fun z hz ↦ Set.disjoint_left.mp (disjoint_greenJClass_of_notMem_isTwoSidedIdeal hI hdisj) hz
  intro x y ⟨h₁, h₂⟩
  rcases idealNormalCon_iff.mp h₁ with ⟨hxI, hyI⟩ | hnu₁ | rfl
  · exact Or.inl ⟨hxI, hyI⟩
  · rcases idealNormalCon_iff.mp h₂ with ⟨hxI, _⟩ | hnu₂ | rfl
    · exact (hDisj hnu₁.1 hxI).elim
    · exact Or.inr (Or.inl ((nuRel_inf hD N₁ N₂).mpr ⟨hnu₁, hnu₂⟩))
    · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inr rfl)
/-- `Semigroup.idealNormalCon` preserves binary joins `⊔` of normal subgroups. -/
theorem idealNormalCon_sup {I : Set S} (hI : IsTwoSidedIdeal I) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N₁ N₂ : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N₁.Normal] [N₂.Normal] :
    idealNormalCon hI hD hdisj hmin (N₁ ⊔ N₂) =
      idealNormalCon hI hD hdisj hmin N₁ ⊔ idealNormalCon hI hD hdisj hmin N₂ := by
  refine le_antisymm ?_
    (sup_le (idealNormalCon_mono hI hD hdisj hmin le_sup_left)
      (idealNormalCon_mono hI hD hdisj hmin le_sup_right))
  let c₁ := idealNormalCon hI hD hdisj hmin N₁
  let c₂ := idealNormalCon hI hD hdisj hmin N₂
  intro x y hxy
  rcases idealNormalCon_iff.mp hxy with ⟨hxI, hyI⟩ | hnu | rfl
  · exact (le_sup_left : c₁ ≤ c₁ ⊔ c₂) (Or.inl ⟨hxI, hyI⟩)
  · obtain ⟨w, h₁, h₂⟩ := (nuRel_sup hD N₁ N₂).mp hnu
    exact (c₁ ⊔ c₂).trans
      ((le_sup_left : c₁ ≤ c₁ ⊔ c₂) (Or.inr (Or.inl h₁)))
      ((le_sup_right : c₂ ≤ c₁ ⊔ c₂) (Or.inr (Or.inl h₂)))
  · exact (c₁ ⊔ c₂).refl x
/-- Bundled `LatticeHom` from `Con (IdempotentPoset.MaximalSubgroup e)` (canonically
order-isomorphic to the lattice of normal subgroups of $H_e$) into `Con S`. -/
noncomputable def idealNormalConGroupConLatticeHom {I : Set S} (hI : IsTwoSidedIdeal I)
    {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I) :
    LatticeHom (Con (IdempotentPoset.MaximalSubgroup e)) (Con S) where
  toFun c := idealNormalCon hI hD hdisj hmin c.subgroup
  map_sup' c₁ c₂ := by
    let emb := idealNormalConOrderEmbedding hI hD hdisj hmin
    have hEq : (c₁ ⊔ c₂).subgroup = c₁.subgroup ⊔ c₂.subgroup := by
      refine le_antisymm ?_
        (sup_le (fun _ hg ↦ (le_sup_left : c₁ ≤ c₁ ⊔ c₂) hg)
          (fun _ hg ↦ (le_sup_right : c₂ ≤ c₁ ⊔ c₂) hg))
      let K : Subgroup (IdempotentPoset.MaximalSubgroup e) := c₁.subgroup ⊔ c₂.subgroup
      have hsub : ∀ {c : Con (IdempotentPoset.MaximalSubgroup e)},
          c.subgroup ≤ K → c ≤ QuotientGroup.con K := by
        intro c hc x y hxy
        have h1 : c (x⁻¹ * y) 1 := by
          have hm := c.symm (c.mul (c.refl x⁻¹) hxy)
          rwa [inv_mul_cancel] at hm
        have hK : QuotientGroup.con K (x⁻¹ * y) 1 := by
          rw [← Con.mem_subgroup_iff, Con.subgroup_quotientGroupCon K]
          exact hc (Con.mem_subgroup_iff.mpr h1)
        have hm := (QuotientGroup.con K).mul ((QuotientGroup.con K).refl x)
          ((QuotientGroup.con K).symm hK)
        rwa [mul_one, mul_inv_cancel_left] at hm
      have hle : c₁ ⊔ c₂ ≤ QuotientGroup.con K := sup_le (hsub le_sup_left) (hsub le_sup_right)
      intro g hg
      have hK : g ∈ (QuotientGroup.con K).subgroup := hle hg
      rwa [Con.subgroup_quotientGroupCon K] at hK
    have hemb : emb ⟨(c₁ ⊔ c₂).subgroup, inferInstance⟩ =
        emb ⟨c₁.subgroup ⊔ c₂.subgroup, inferInstance⟩ :=
      congrArg emb (Subtype.ext hEq)
    exact hemb.trans (idealNormalCon_sup hI hD hdisj hmin c₁.subgroup c₂.subgroup)
  map_inf' c₁ c₂ := by
    let emb := idealNormalConOrderEmbedding hI hD hdisj hmin
    have hEq : (c₁ ⊓ c₂).subgroup = c₁.subgroup ⊓ c₂.subgroup := rfl
    have hemb : emb ⟨(c₁ ⊓ c₂).subgroup, inferInstance⟩ =
        emb ⟨c₁.subgroup ⊓ c₂.subgroup, inferInstance⟩ :=
      congrArg emb (Subtype.ext hEq)
    exact hemb.trans (idealNormalCon_inf hI hD hdisj hmin c₁.subgroup c₂.subgroup)
/-- Evaluation of `Semigroup.idealNormalConGroupConLatticeHom`. -/
@[simp, grind =]
theorem idealNormalConGroupConLatticeHom_apply {I : Set S} (hI : IsTwoSidedIdeal I)
    {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (c : Con (IdempotentPoset.MaximalSubgroup e)) :
    idealNormalConGroupConLatticeHom hI hD hdisj hmin c =
      idealNormalCon hI hD hdisj hmin c.subgroup := by rfl
/-- The normal subgroup $N_\sigma(e) = \{g \in H_e \mid (e, g) \in \sigma\} \trianglelefteq H_e$
associated to an arbitrary congruence `σ : Con S` and idempotent `e : IdempotentPoset S`. -/
def conNormalSubgroup (σ : Con S) (e : IdempotentPoset S) :
    Subgroup (IdempotentPoset.MaximalSubgroup e) where
  carrier := {g | σ e.val g.val}
  one_mem' := σ.refl e.val
  mul_mem' {x y} hx hy := by
    have hmul : σ (e.val * e.val) (x.val * y.val) := σ.mul hx hy
    rwa [e.isIdempotent.eq] at hmul
  inv_mem' {x} hx := by
    have h₁ : σ (x.val * (x⁻¹).val) (e.val * (x⁻¹).val) :=
      σ.symm (σ.mul hx (σ.refl (x⁻¹).val))
    have h₂ : x.val * (x⁻¹).val = e.val :=
      congrArg IdempotentPoset.MaximalSubgroup.val (mul_inv_cancel x)
    rwa [h₂, e.isIdempotent.mul_eq_right_of_greenRLE (x⁻¹).mem.greenR.1] at h₁
/-- Membership characterization for `Semigroup.conNormalSubgroup`. -/
@[simp, grind =]
theorem mem_conNormalSubgroup_iff {σ : Con S} {e : IdempotentPoset S}
    {g : IdempotentPoset.MaximalSubgroup e} :
    g ∈ conNormalSubgroup σ e ↔ σ e.val g.val := by rfl
/-- `Semigroup.conNormalSubgroup σ e` is a normal subgroup of `MaximalSubgroup e`. -/
instance instNormalConNormalSubgroup (σ : Con S) (e : IdempotentPoset S) :
    (conNormalSubgroup σ e).Normal where
  conj_mem n hn g := by
    have hconj : σ (g.val * e.val * (g⁻¹).val) (g.val * n.val * (g⁻¹).val) :=
      σ.mul (σ.mul (σ.refl g.val) hn) (σ.refl (g⁻¹).val)
    have hid : g.val * e.val * (g⁻¹).val = e.val := by
      rw [e.isIdempotent.mul_eq_left_of_greenLLE g.mem.greenL.1]
      exact congrArg IdempotentPoset.MaximalSubgroup.val (mul_inv_cancel g)
    rwa [mem_conNormalSubgroup_iff, IdempotentPoset.MaximalSubgroup.val_mul,
      IdempotentPoset.MaximalSubgroup.val_mul, ← hid]
/-- **East–Ruškuc trace theorem on a stable $\mathcal{J}$-class**: for any congruence `σ : Con S`
and any idempotent `e : IdempotentPoset S` whose $\mathcal{J}$-class $J_e$ is stable, the
$\mathcal{H}$-trace $(\sigma \cap \mathcal{H})|_{J_e}$ equals
`Semigroup.nuRel e (conNormalSubgroup σ e)`. -/
theorem con_inter_greenH_on_greenJClass_eq_nuRel (σ : Con S) {e : IdempotentPoset S}
    (hD : IsStableJClass (greenJClass e.val)) (u v : S) :
    (u ∈ greenJClass e.val ∧ v ∈ greenJClass e.val ∧ σ u v ∧ GreenH u v) ↔
      nuRel e (conNormalSubgroup σ e) u v := by
  refine ⟨fun ⟨hu, _, hσ, hH⟩ ↦ ?_, fun hnu ↦ ?_⟩
  · obtain ⟨_, c', _, d', -, -, -, -, -, -, hcoord, -, hiff⟩ :=
      exists_eggboxCoord_of_isStableJClass hD hu
    have hmu := (hcoord u (mem_greenHClass_self u)).2
    have hmv := (hcoord v hH.symm).2
    let gu : IdempotentPoset.MaximalSubgroup e := ⟨c' * u * d', hmu⟩
    let gv : IdempotentPoset.MaximalSubgroup e := ⟨c' * v * d', hmv⟩
    refine (hiff (conNormalSubgroup σ e) u v (mem_greenHClass_self u) hH.symm hmu hmv).mpr ?_
    rw [mem_conNormalSubgroup_iff]
    have hσ_coord : σ gu.val gv.val :=
      σ.mul (σ.mul (σ.refl c') hσ) (σ.refl d')
    have hσ_inv : σ ((gu⁻¹).val * gu.val) ((gu⁻¹).val * gv.val) :=
      σ.mul (σ.refl (gu⁻¹).val) hσ_coord
    have hid : (gu⁻¹).val * gu.val = e.val :=
      congrArg IdempotentPoset.MaximalSubgroup.val (inv_mul_cancel gu)
    rwa [hid] at hσ_inv
  · rcases nuRel_iff_coe.mp hnu with ⟨hu, hv, x, hx, y, hy, a, b, hxu, hyv⟩
    exact ⟨hu, hv, con_mulWithOne (σ.trans (σ.symm hx) hy) hxu hyv, nuRel_sub_greenH hD hnu⟩
/-- Taking `Semigroup.conNormalSubgroup` of `Semigroup.idealNormalCon` recovers $N$. -/
@[simp]
theorem conNormalSubgroup_idealNormalCon {I : Set S} (hI : IsTwoSidedIdeal I)
    {e : IdempotentPoset S} (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
    (hmin : ∀ y : S, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I)
    (N : Subgroup (IdempotentPoset.MaximalSubgroup e)) [N.Normal] :
    conNormalSubgroup (idealNormalCon hI hD hdisj hmin N) e = N := by
  ext g
  rw [mem_conNormalSubgroup_iff, idealNormalCon_iff]
  refine ⟨fun h ↦ ?_, fun hg ↦ Or.inr (Or.inl ((nuRel_idempotent_iff hD N g).mpr hg))⟩
  rcases h with ⟨heI, _⟩ | hnu | heq
  · exact (hdisj heI).elim
  · exact (nuRel_idempotent_iff hD N g).mp hnu
  · have hg1 : g = 1 := IdempotentPoset.MaximalSubgroup.ext heq.symm
    exact hg1 ▸ N.one_mem

end StableJClassAndNuRel

/-! ### 5. Concrete Non-Vacuity Witness on `(ZMod 3, *)` -/

section NonVacuity

/-- Concrete non-vacuity witness on the finite 3-element multiplicative semigroup `ZMod 3`:
with zero ideal $I = \{0\}$ and unit idempotent $e = 1$, `Semigroup.idealNormalCon` produces a
strict three-level chain `reesCon hI = idealNormalCon ... ⊥ < idealNormalCon ... ⊤ < ⊤`. -/
theorem exists_strictChain_idealNormalCon_zmod_three :
    ∃ (I : Set (ZMod 3)) (hI : IsTwoSidedIdeal I) (e : IdempotentPoset (ZMod 3))
      (hD : IsStableJClass (greenJClass e.val)) (hdisj : e.val ∉ I)
      (hmin : ∀ y : ZMod 3, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I),
      I.Nonempty ∧
      idealNormalCon hI hD hdisj hmin ⊥ = reesCon hI ∧
      idealNormalCon hI hD hdisj hmin ⊥ < idealNormalCon hI hD hdisj hmin ⊤ ∧
      idealNormalCon hI hD hdisj hmin ⊤ < (⊤ : Con (ZMod 3)) := by
  let I : Set (ZMod 3) := {0}
  have hI : IsTwoSidedIdeal I :=
    ⟨fun s _ hx ↦ by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, mul_zero],
      fun _ s hx ↦ by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, zero_mul]⟩
  let e : IdempotentPoset (ZMod 3) := ⟨1, IsIdempotentElem.one⟩
  have hD : IsStableJClass (greenJClass e.val) := isStableJClass_greenJClass_of_finite e.val
  have hdisj : e.val ∉ I := by
    simp only [I, e, Set.mem_singleton_iff]
    decide
  have h2H : (2 : ZMod 3) ∈ greenHClass e.val :=
    ⟨greenL_monoid_iff.mpr ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩,
      greenR_monoid_iff.mpr ⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩⟩
  have hmin : ∀ y : ZMod 3, GreenJLE y e.val → y ∈ greenJClass e.val ∨ y ∈ I := by
    intro y _
    fin_cases y
    · exact Or.inr rfl
    · exact Or.inl (GreenJ.refl 1)
    · exact Or.inl h2H.greenD.greenJ
  refine ⟨I, hI, e, hD, hdisj, hmin, ⟨0, rfl⟩,
    idealNormalCon_bot_eq_reesCon hI hD hdisj hmin, ?_, ?_⟩
  · rw [lt_iff_le_and_ne]
    refine ⟨idealNormalCon_mono hI hD hdisj hmin bot_le, fun hEq ↦ ?_⟩
    have htop_le : (⊤ : Subgroup (IdempotentPoset.MaximalSubgroup e)) ≤ ⊥ :=
      (idealNormalCon_le_iff hI hD hdisj hmin ⊤ ⊥).mp hEq.ge
    let x₂ : IdempotentPoset.MaximalSubgroup e := ⟨2, h2H⟩
    have hx₂_eq : x₂ = 1 := Subgroup.mem_bot.mp (htop_le (Subgroup.mem_top x₂))
    have h21 : (2 : ZMod 3) = 1 := congrArg IdempotentPoset.MaximalSubgroup.val hx₂_eq
    exact (by decide : (2 : ZMod 3) ≠ 1) h21
  · rw [lt_iff_le_and_ne]
    refine ⟨le_top, fun hEq ↦ ?_⟩
    have h10_rel : idealNormalCon hI hD hdisj hmin ⊤ e.val (0 : ZMod 3) :=
      hEq.symm ▸ trivial
    rcases idealNormalCon_iff.mp h10_rel with ⟨heI, _⟩ | hnu | heq
    · exact hdisj heI
    · exact Set.disjoint_left.mp
        (disjoint_greenJClass_of_notMem_isTwoSidedIdeal hI hdisj) hnu.2.1 rfl
    · exact (by decide : (1 : ZMod 3) ≠ 0) heq

end NonVacuity

end Semigroup
