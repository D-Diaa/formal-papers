module

public import PaperLib.GroupTheory.Semigroup.InverseHull
public import PaperLib.GroupTheory.Semigroup.Schutzenberger
public import Mathlib.GroupTheory.Finiteness

/-!
# Left Schützenberger Groups and Right Cancellative Monoids

Left Schützenberger permutation groups $\Lambda(H_a) \le \mathrm{Perm}(H_a)$ of arbitrary
semigroups together with the canonical basepoint isomorphism $\Lambda(H_a) \simeq^* \Gamma(H_a)$
and invariance under multiplicative equivalences; Green's relations, unit-closure, finite
generation of unit groups, and Schützenberger-group embeddings into the group of units for right
cancellative, left cancellative, two-sided cancellative, and group-embeddable monoids; the
identification of the right-unit submonoid of the inverse hull $\Sigma(M)$ of a right cancellative
monoid $M$ with $M$ itself; the canonical isomorphism $M^\times \simeq^* (R_1(M))^\times$ for any
monoid; and concrete examples on `Multiplicative ℕ` and `Multiplicative ℤ`.

## Main declarations

- `Semigroup.leftSchutzenbergerStab`, `Semigroup.mem_leftSchutzenbergerStab_iff`,
  `Semigroup.mem_leftSchutzenbergerStab_iff_exists`,
  `Semigroup.mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem`,
  `Semigroup.leftSchutzenbergerSubmonoid`, `Semigroup.leftSchutzenbergerPerm`,
  `Semigroup.LeftSchutzenbergerGroup`, `Semigroup.mem_leftSchutzenbergerGroup_iff`,
  `Semigroup.leftSchutzenbergerPermHom`.
- `Semigroup.leftSchutzenbergerGroup_comm_schutzenbergerGroup`,
  `Semigroup.leftSchutzenbergerGroup_apply_injective`,
  `Semigroup.existsUnique_leftSchutzenbergerGroup_apply`, `Semigroup.leftSchutzenbergerElt`,
  `Semigroup.leftSchutzenbergerGroupMulEquivRight`,
  `Semigroup.schutzenbergerGroupMulEquivOfMulEquiv`.
- `Monoid.greenL_iff_exists_unit_mul`, `Monoid.greenLClass_eq_image_units`,
  `Monoid.isUnit_mul_iff_of_isRightCancelMul`, `Monoid.units_closure_inter_of_isRightCancelMul`,
  `Monoid.group_fg_units_of_isRightCancelMul`,
  `Monoid.schutzenbergerGroupToUnitsOfRightCancel`,
  `Monoid.mem_range_schutzenbergerGroupToUnitsOfRightCancel_iff`,
  `Monoid.schutzenbergerGroupMulEquivSubgroupUnitsOfRightCancel`.
- `Monoid.greenR_iff_exists_mul_unit`, `Monoid.greenRClass_eq_image_units`,
  `Monoid.isUnit_mul_iff_of_isLeftCancelMul`, `Monoid.units_closure_inter_of_isLeftCancelMul`,
  `Monoid.group_fg_units_of_isLeftCancelMul`,
  `Monoid.schutzenbergerGroupToUnitsOfLeftCancel`,
  `Monoid.mem_range_schutzenbergerGroupToUnitsOfLeftCancel_iff`,
  `Monoid.schutzenbergerGroupMulEquivSubgroupUnitsOfLeftCancel`.
- `Monoid.greenHClass_eq_inter_units`, `Monoid.greenDClass_eq_units_mul_units`,
  `Monoid.unitsImageSubgroup`, `Monoid.mem_unitsImageSubgroup_iff`,
  `Monoid.mem_unitsImageSubgroup_inf_conj_iff`, `Monoid.schutzenbergerGroupMulEquivConjInter`.
- `LeftAmple.mem_rightUnitSubmonoid_inverseHull_iff`,
  `LeftAmple.rightUnitSubmonoid_inverseHull_eq_mrange`,
  `LeftAmple.mulEquivRightUnitSubmonoidInverseHull`,
  `Monoid.unitsMulEquivRightUnitSubmonoidUnits`.
-/

@[expose] public section

/-! ### 1. Left Schützenberger Group, Left–Right Isomorphism, and `MulEquiv` Invariance -/

namespace Semigroup

section LeftSchutzenberger
variable {S : Type*} [Semigroup S]

private lemma mulWithOneLeft_one (x : S) : mulWithOneLeft (1 : WithOne S) x = x := rfl

private lemma mulWithOneLeft_mul (u v : WithOne S) (x : S) :
    mulWithOneLeft u (mulWithOneLeft v x) = mulWithOneLeft (u * v) x :=
  WithOne.coe_inj.mp (by rw [coe_mulWithOneLeft, coe_mulWithOneLeft, coe_mulWithOneLeft, mul_assoc])

private lemma mulWithOneLeft_mulWithOneRight (u : WithOne S) (x : S) (v : WithOne S) :
    mulWithOneRight (mulWithOneLeft u x) v = mulWithOneLeft u (mulWithOneRight x v) :=
  WithOne.coe_inj.mp (by simp only [coe_mulWithOneRight, coe_mulWithOneLeft, mul_assoc])

/-- The left Schützenberger stabilizer $P_L(H_a) = \{u \in S^1 \mid u H_a = H_a\}$. -/
def leftSchutzenbergerStab (a : S) : Set (WithOne S) :=
  {u | (fun x ↦ mulWithOneLeft u x) '' greenHClass a = greenHClass a}

lemma leftSchutzenbergerStab_def (a : S) :
    leftSchutzenbergerStab a =
      {u | (fun x ↦ mulWithOneLeft u x) '' greenHClass a = greenHClass a} := rfl

@[simp, grind =] theorem mem_leftSchutzenbergerStab_iff {a : S} {u : WithOne S} :
    u ∈ leftSchutzenbergerStab a ↔
      (fun x ↦ mulWithOneLeft u x) '' greenHClass a = greenHClass a := Iff.rfl

/-- $u \in P_L(H_a)$ iff $u H_a \cap H_a \ne \emptyset$. -/
theorem mem_leftSchutzenbergerStab_iff_exists {a : S} {u : WithOne S} :
    u ∈ leftSchutzenbergerStab a ↔ ∃ x ∈ greenHClass a, mulWithOneLeft u x ∈ greenHClass a := by
  refine ⟨fun hu ↦ ⟨a, mem_greenHClass_self a, ?_⟩, fun ⟨x, hx, hux⟩ ↦ ?_⟩
  · have hmem : mulWithOneLeft u a ∈ (fun x ↦ mulWithOneLeft u x) '' greenHClass a :=
      Set.mem_image_of_mem _ (mem_greenHClass_self a)
    rwa [mem_leftSchutzenbergerStab_iff.mp hu] at hmem
  · obtain ⟨v, hv⟩ := (hx.greenL.trans hux.greenL.symm).1
    let e := greenHClassEquivOfLeftMul (a := x) (b := mulWithOneLeft u x)
      (coe_mulWithOneLeft u x).symm hv
    have hHx : greenHClass x = greenHClass a := greenHClass_eq_of_greenH hx
    have hHux : greenHClass (mulWithOneLeft u x) = greenHClass a := greenHClass_eq_of_greenH hux
    ext y
    refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨z, hz, rfl⟩; exact hHux ▸ (e ⟨z, hHx.symm ▸ hz⟩).2
    · exact ⟨(e.symm ⟨y, hHux.symm.subset hy⟩).1,
        hHx.subset (e.symm ⟨y, hHux.symm.subset hy⟩).2,
        congrArg Subtype.val (e.apply_symm_apply ⟨y, hHux.symm.subset hy⟩)⟩

/-- $u \in P_L(H_a)$ iff $u a \in H_a$. -/
theorem mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem {a : S} {u : WithOne S} :
    u ∈ leftSchutzenbergerStab a ↔ mulWithOneLeft u a ∈ greenHClass a :=
  ⟨fun hu ↦ hu ▸ Set.mem_image_of_mem _ (mem_greenHClass_self a),
    fun ha ↦ mem_leftSchutzenbergerStab_iff_exists.mpr ⟨a, mem_greenHClass_self a, ha⟩⟩

/-- Left multiplication by $u \in P_L(H_a)$ preserves membership in $H_a$. -/
theorem mulWithOneLeft_mem_greenHClass_of_mem {a x : S} {u : WithOne S}
    (hu : u ∈ leftSchutzenbergerStab a) (hx : x ∈ greenHClass a) :
    mulWithOneLeft u x ∈ greenHClass a :=
  hu ▸ Set.mem_image_of_mem _ hx

/-- The left Schützenberger stabilizer $P_L(H_a)$ as a `Submonoid` of $S^1$. -/
def leftSchutzenbergerSubmonoid (a : S) : Submonoid (WithOne S) where
  carrier := leftSchutzenbergerStab a
  one_mem' := mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mpr (by
    rw [mulWithOneLeft_one]; exact mem_greenHClass_self a)
  mul_mem' {u v} hu hv := mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mpr (by
    rw [← mulWithOneLeft_mul]
    exact mulWithOneLeft_mem_greenHClass_of_mem hu
      (mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mp hv))

@[simp, grind =] theorem mem_leftSchutzenbergerSubmonoid_iff {a : S} {u : WithOne S} :
    u ∈ leftSchutzenbergerSubmonoid a ↔ u ∈ leftSchutzenbergerStab a := Iff.rfl

@[simp] theorem coe_leftSchutzenbergerSubmonoid (a : S) :
    (leftSchutzenbergerSubmonoid a : Set (WithOne S)) = leftSchutzenbergerStab a := rfl

/-- Any left stabilizer element $u \in P_L(H_a)$ admits a left return multiplier $v \in S^1$ with
$v (u a) = a$. -/
theorem exists_left_inv_of_mem_leftSchutzenbergerStab {a : S} (u : leftSchutzenbergerStab a) :
    ∃ v : WithOne S, v * WithOne.coe (mulWithOneLeft u.1 a) = WithOne.coe a :=
  (mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mp u.2).greenL.2

/-- Left translation permutation $\lambda_u \in \mathrm{Perm}(H_a)$ induced by
$u \in P_L(H_a)$. -/
noncomputable def leftSchutzenbergerPerm (a : S) (u : leftSchutzenbergerStab a) :
    Equiv.Perm (greenHClass a) :=
  let hv := (exists_left_inv_of_mem_leftSchutzenbergerStab u).choose_spec
  let e := greenHClassEquivOfLeftMul (a := a) (b := mulWithOneLeft u.1 a)
    (coe_mulWithOneLeft u.1 a).symm hv
  have hEq : greenHClass (mulWithOneLeft u.1 a) = greenHClass a :=
    greenHClass_eq_of_greenH (mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mp u.2)
  { toFun := fun x ↦ ⟨(e x).1, hEq.subset (e x).2⟩
    invFun := fun y ↦ e.symm ⟨y.1, hEq.symm.subset y.2⟩
    left_inv := fun x ↦ e.left_inv x
    right_inv := fun y ↦ Subtype.ext
      (show (e (e.symm ⟨y.1, hEq.symm.subset y.2⟩)).1 = y.1 from
        congrArg Subtype.val (e.apply_symm_apply ⟨y.1, hEq.symm.subset y.2⟩)) }

@[simp, grind =] theorem coe_leftSchutzenbergerPerm_apply (a : S) (u : leftSchutzenbergerStab a)
    (x : greenHClass a) :
    ((leftSchutzenbergerPerm a u x : greenHClass a) : S) = mulWithOneLeft u.1 x.1 := rfl

@[simp] theorem leftSchutzenbergerPerm_one (a : S) :
    leftSchutzenbergerPerm a ⟨1, (leftSchutzenbergerSubmonoid a).one_mem⟩ = 1 :=
  Equiv.ext fun x ↦ Subtype.ext (by rw [coe_leftSchutzenbergerPerm_apply, mulWithOneLeft_one]; rfl)

@[simp] theorem leftSchutzenbergerPerm_mul (a : S) (u v : leftSchutzenbergerSubmonoid a) :
    leftSchutzenbergerPerm a
        ⟨(u : WithOne S) * (v : WithOne S), (leftSchutzenbergerSubmonoid a).mul_mem u.2 v.2⟩ =
      leftSchutzenbergerPerm a ⟨u.1, u.2⟩ * leftSchutzenbergerPerm a ⟨v.1, v.2⟩ :=
  Equiv.ext fun x ↦ Subtype.ext (by
    rw [Equiv.Perm.mul_apply, coe_leftSchutzenbergerPerm_apply, coe_leftSchutzenbergerPerm_apply,
      coe_leftSchutzenbergerPerm_apply, mulWithOneLeft_mul])

@[simp] theorem mulWithOneLeft_coe_leftSchutzenbergerPerm_symm (a : S)
    (u : leftSchutzenbergerStab a) (x : greenHClass a) :
    mulWithOneLeft u.1 ((leftSchutzenbergerPerm a u).symm x).1 = x.1 := by
  simpa only [coe_leftSchutzenbergerPerm_apply] using
    congrArg Subtype.val ((leftSchutzenbergerPerm a u).apply_symm_apply x)

/-- The left Schützenberger group $\Lambda(H_a) = \{\lambda_u \mid u \in P_L(H_a)\} \le
\mathrm{Perm}(H_a)$. -/
noncomputable def LeftSchutzenbergerGroup (a : S) : Subgroup (Equiv.Perm (greenHClass a)) where
  carrier := {g | ∃ u : leftSchutzenbergerStab a, leftSchutzenbergerPerm a u = g}
  mul_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    exact ⟨⟨u.1 * v.1, (leftSchutzenbergerSubmonoid a).mul_mem u.2 v.2⟩,
      leftSchutzenbergerPerm_mul a ⟨u.1, u.2⟩ ⟨v.1, v.2⟩⟩
  one_mem' := ⟨⟨1, (leftSchutzenbergerSubmonoid a).one_mem⟩, leftSchutzenbergerPerm_one a⟩
  inv_mem' := by
    rintro _ ⟨u, rfl⟩
    obtain ⟨v, hv⟩ := exists_left_inv_of_mem_leftSchutzenbergerStab u
    have hv_mem : v ∈ leftSchutzenbergerStab a := mem_leftSchutzenbergerStab_iff_exists.mpr
      ⟨mulWithOneLeft u.1 a, mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mp u.2, by
        have heq : mulWithOneLeft v (mulWithOneLeft u.1 a) = a :=
          WithOne.coe_inj.mp ((coe_mulWithOneLeft v _).trans hv)
        rw [heq]; exact mem_greenHClass_self a⟩
    refine ⟨⟨v, hv_mem⟩, eq_inv_of_mul_eq_one_left (Equiv.ext fun x ↦ Subtype.ext ?_)⟩
    obtain ⟨s, hs⟩ := x.2.greenR.1
    rw [Equiv.Perm.mul_apply, coe_leftSchutzenbergerPerm_apply, coe_leftSchutzenbergerPerm_apply]
    exact WithOne.coe_inj.mp (by
      rw [coe_mulWithOneLeft, coe_mulWithOneLeft, ← hs, ← mul_assoc u.1, ← mul_assoc v,
        ← coe_mulWithOneLeft u.1 a, hv, hs]; rfl)

theorem mem_leftSchutzenbergerGroup_iff {a : S}
    {g : Equiv.Perm (greenHClass a)} :
    g ∈ LeftSchutzenbergerGroup a ↔
      ∃ u : leftSchutzenbergerStab a, leftSchutzenbergerPerm a u = g := Iff.rfl

/-- Canonical surjective monoid homomorphism $P_L(H_a) \to^* \Lambda(H_a)$. -/
noncomputable def leftSchutzenbergerPermHom (a : S) :
    leftSchutzenbergerSubmonoid a →* LeftSchutzenbergerGroup a where
  toFun u := ⟨leftSchutzenbergerPerm a ⟨u.1, u.2⟩, ⟨⟨u.1, u.2⟩, rfl⟩⟩
  map_one' := Subtype.ext (leftSchutzenbergerPerm_one a)
  map_mul' u v := Subtype.ext (by
    change leftSchutzenbergerPerm a ⟨(u * v).1, (u * v).2⟩ =
      leftSchutzenbergerPerm a ⟨u.1, u.2⟩ * leftSchutzenbergerPerm a ⟨v.1, v.2⟩
    simpa only [Submonoid.coe_mul] using leftSchutzenbergerPerm_mul a u v)

@[simp, grind =] theorem coe_leftSchutzenbergerPermHom (a : S) (u : leftSchutzenbergerSubmonoid a) :
    (leftSchutzenbergerPermHom a u : Equiv.Perm (greenHClass a)) =
      leftSchutzenbergerPerm a ⟨u.1, u.2⟩ := rfl

/-- `Semigroup.leftSchutzenbergerPermHom` is surjective onto `Semigroup.LeftSchutzenbergerGroup`.
-/
theorem leftSchutzenbergerPermHom_surjective (a : S) :
    Function.Surjective (leftSchutzenbergerPermHom a) := by
  rintro ⟨_, ⟨u, rfl⟩⟩; exact ⟨⟨u.1, u.2⟩, rfl⟩

/-- Left and right Schützenberger translation permutations commute on $H_a$. -/
theorem leftSchutzenbergerPerm_comm_schutzenbergerPerm (a : S) (u : leftSchutzenbergerStab a)
    (v : schutzenbergerStab a) (x : greenHClass a) :
    leftSchutzenbergerPerm a u (schutzenbergerPerm a v x) =
      schutzenbergerPerm a v (leftSchutzenbergerPerm a u x) :=
  Subtype.ext (by
    rw [coe_leftSchutzenbergerPerm_apply, coe_schutzenbergerPerm_apply,
      coe_schutzenbergerPerm_apply, coe_leftSchutzenbergerPerm_apply,
      mulWithOneLeft_mulWithOneRight])

/-- The actions of $\Lambda(H_a)$ and $\Gamma(H_a)$ on $H_a$ commute. -/
theorem leftSchutzenbergerGroup_comm_schutzenbergerGroup {a : S}
    (g : LeftSchutzenbergerGroup a) (r : SchutzenbergerGroup a) (x : greenHClass a) :
    g.1 (r.1.unop x) = r.1.unop (g.1 x) := by
  obtain ⟨u, hu⟩ := g.2; obtain ⟨v, hv⟩ := r.2
  rw [← hu, ← hv, MulOpposite.unop_op]
  exact leftSchutzenbergerPerm_comm_schutzenbergerPerm a u v x

/-- Evaluation at any $x \in H_a$ is injective on $\Lambda(H_a)$. -/
theorem leftSchutzenbergerGroup_apply_injective {a : S} (x : greenHClass a) :
    Function.Injective (fun g : LeftSchutzenbergerGroup a ↦ g.1 x) := by
  intro g₁ g₂ hEq
  obtain ⟨u, hu⟩ := g₁.2; obtain ⟨v, hv⟩ := g₂.2
  refine Subtype.ext (hu.symm.trans ((Equiv.ext fun z ↦ Subtype.ext ?_).trans hv))
  have hux : u.1 * WithOne.coe x.1 = v.1 * WithOne.coe x.1 := by
    rw [← coe_mulWithOneLeft, ← coe_mulWithOneLeft, ← coe_leftSchutzenbergerPerm_apply a u x,
      ← coe_leftSchutzenbergerPerm_apply a v x]
    have h1 : leftSchutzenbergerPerm a u x = leftSchutzenbergerPerm a v x := by
      simpa only [hu, hv] using hEq
    exact congrArg (WithOne.coe ∘ Subtype.val) h1
  obtain ⟨s, hs⟩ := (z.2.greenR.trans x.2.greenR.symm).1
  rw [coe_leftSchutzenbergerPerm_apply, coe_leftSchutzenbergerPerm_apply]
  exact WithOne.coe_inj.mp (by
    rw [coe_mulWithOneLeft, coe_mulWithOneLeft, ← hs, ← mul_assoc, ← mul_assoc, hux])

/-- $\Lambda(H_a)$ acts simply transitively on $H_a$. -/
theorem existsUnique_leftSchutzenbergerGroup_apply {a : S} (x y : greenHClass a) :
    ∃! g : LeftSchutzenbergerGroup a, g.1 x = y := by
  obtain ⟨u, hu⟩ := (y.2.greenL.trans x.2.greenL.symm).1
  have hu_mem : u ∈ leftSchutzenbergerStab a := mem_leftSchutzenbergerStab_iff_exists.mpr
    ⟨x.1, x.2, WithOne.coe_inj.mp ((coe_mulWithOneLeft u x.1).trans hu) ▸ y.2⟩
  let g : LeftSchutzenbergerGroup a :=
    ⟨leftSchutzenbergerPerm a ⟨u, hu_mem⟩, ⟨⟨u, hu_mem⟩, rfl⟩⟩
  have hxy : g.1 x = y := Subtype.ext (by
    change ((leftSchutzenbergerPerm a ⟨u, hu_mem⟩ x : greenHClass a) : S) = y.1
    rw [coe_leftSchutzenbergerPerm_apply]
    exact WithOne.coe_inj.mp ((coe_mulWithOneLeft u x.1).trans hu))
  exact ⟨g, hxy, fun g' hg' ↦ leftSchutzenbergerGroup_apply_injective x (hg'.trans hxy.symm)⟩

/-- Unique element $\lambda_{h, y} \in \Lambda(H_a)$ mapping $h$ to $y$. -/
noncomputable def leftSchutzenbergerElt {a : S} (h y : greenHClass a) :
    LeftSchutzenbergerGroup a :=
  Classical.choose (existsUnique_leftSchutzenbergerGroup_apply h y).exists

@[simp, grind =] theorem leftSchutzenbergerElt_apply {a : S} (h y : greenHClass a) :
    (leftSchutzenbergerElt h y).1 h = y :=
  Classical.choose_spec (existsUnique_leftSchutzenbergerGroup_apply h y).exists

/-- Uniqueness characterization of `Semigroup.leftSchutzenbergerElt`. -/
theorem leftSchutzenbergerElt_eq_of_apply_eq {a : S} {h y : greenHClass a}
    {g : LeftSchutzenbergerGroup a} (hg : g.1 h = y) : g = leftSchutzenbergerElt h y :=
  leftSchutzenbergerGroup_apply_injective h (hg.trans (leftSchutzenbergerElt_apply h y).symm)

@[simp] theorem leftSchutzenbergerElt_self {a : S} (h : greenHClass a) :
    leftSchutzenbergerElt h h = 1 :=
  (leftSchutzenbergerElt_eq_of_apply_eq (g := 1) rfl).symm

/-- Injectivity of $y \mapsto \lambda_{h, y}$. -/
theorem leftSchutzenbergerElt_injective {a : S} (h : greenHClass a) :
    Function.Injective (leftSchutzenbergerElt h) := fun x y hxy ↦ by
  have hx := leftSchutzenbergerElt_apply h x
  rw [hxy] at hx; exact hx.symm.trans (leftSchutzenbergerElt_apply h y)

/-- Canonical basepoint isomorphism $\Lambda(H_a) \simeq^* \Gamma(H_a)$ sending $g \in \Lambda(H_a)$
to the unique $r \in \Gamma(H_a)$ with $r^{\mathrm{unop}}(a) = g(a)$. -/
noncomputable def leftSchutzenbergerGroupMulEquivRight (a : S) :
    LeftSchutzenbergerGroup a ≃* SchutzenbergerGroup a :=
  let ha : greenHClass a := ⟨a, mem_greenHClass_self a⟩
  { toFun := fun g ↦ schutzenbergerElt ha (g.1 ha)
    invFun := fun r ↦ leftSchutzenbergerElt ha (r.1.unop ha)
    left_inv := fun g ↦
      (leftSchutzenbergerElt_eq_of_apply_eq (schutzenbergerElt_apply ha (g.1 ha)).symm).symm
    right_inv := fun r ↦
      (schutzenbergerElt_eq_of_apply_eq (leftSchutzenbergerElt_apply ha (r.1.unop ha)).symm).symm
    map_mul' := fun g₁ g₂ ↦ by
      refine (schutzenbergerElt_eq_of_apply_eq ?_).symm
      change (MulOpposite.unop ((schutzenbergerElt ha (g₁.1 ha)).1 *
          (schutzenbergerElt ha (g₂.1 ha)).1)) ha = (g₁ * g₂).1 ha
      rw [MulOpposite.unop_mul, Equiv.Perm.mul_apply, schutzenbergerElt_apply,
        ← leftSchutzenbergerGroup_comm_schutzenbergerGroup g₁, schutzenbergerElt_apply]; rfl }

@[simp, grind =] theorem leftSchutzenbergerGroupMulEquivRight_apply_unop (a : S)
    (g : LeftSchutzenbergerGroup a) :
    (leftSchutzenbergerGroupMulEquivRight a g).1.unop ⟨a, mem_greenHClass_self a⟩ =
      g.1 ⟨a, mem_greenHClass_self a⟩ :=
  schutzenbergerElt_apply ⟨a, mem_greenHClass_self a⟩ (g.1 ⟨a, mem_greenHClass_self a⟩)

@[simp, grind =] theorem leftSchutzenbergerGroupMulEquivRight_symm_apply (a : S)
    (r : SchutzenbergerGroup a) :
    ((leftSchutzenbergerGroupMulEquivRight a).symm r).1 ⟨a, mem_greenHClass_self a⟩ =
      r.1.unop ⟨a, mem_greenHClass_self a⟩ :=
  leftSchutzenbergerElt_apply ⟨a, mem_greenHClass_self a⟩ (r.1.unop ⟨a, mem_greenHClass_self a⟩)

end LeftSchutzenberger

section MulEquivInvariance
variable {S T : Type*} [Semigroup S] [Semigroup T]

private def withOneMapMulEquiv (e : S ≃* T) (u : WithOne S) : WithOne T :=
  WithOne.recOneCoe 1 (fun s ↦ (e s : WithOne T)) u

private lemma mulWithOneRight_withOneMapMulEquiv (e : S ≃* T) (x : S) (u : WithOne S) :
    mulWithOneRight (e x) (withOneMapMulEquiv e u) = e (mulWithOneRight x u) :=
  WithOne.cases_on u rfl (fun s ↦ (map_mul e x s).symm)

private lemma mem_schutzenbergerStab_withOneMapMulEquiv (e : S ≃* T) {a : S} {u : WithOne S}
    (hu : u ∈ schutzenbergerStab a) :
    withOneMapMulEquiv e u ∈ schutzenbergerStab (e a) := by
  rw [mem_schutzenbergerStab_iff_mulWithOneRight_mem] at hu ⊢
  rw [mulWithOneRight_withOneMapMulEquiv]
  exact e.greenH_iff.mpr hu

/-- Isomorphic semigroups have canonically isomorphic Schützenberger groups:
`e : S ≃* T` induces $\Gamma(H_a) \simeq^* \Gamma(H_{e(a)})$. -/
noncomputable def schutzenbergerGroupMulEquivOfMulEquiv (e : S ≃* T) (a : S) :
    SchutzenbergerGroup a ≃* SchutzenbergerGroup (e a) :=
  let eH : greenHClass a ≃ greenHClass (e a) :=
    { toFun := fun x ↦ ⟨e x.1, e.greenH_iff.mpr x.2⟩
      invFun := fun y ↦ ⟨e.symm y.1, e.greenH_iff.mp (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
  { toFun := fun g ↦ ⟨MulOpposite.op (eH.permCongr g.1.unop), by
      obtain ⟨u, hu⟩ := g.2
      refine ⟨⟨withOneMapMulEquiv e u.1, mem_schutzenbergerStab_withOneMapMulEquiv e u.2⟩,
        congrArg MulOpposite.op (Equiv.ext fun y ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight y.1 (withOneMapMulEquiv e u.1) = e (g.1.unop (eH.symm y)).1
      rw [← hu, MulOpposite.unop_op, coe_schutzenbergerPerm_apply,
        ← mulWithOneRight_withOneMapMulEquiv]
      exact congrArg (mulWithOneRight · (withOneMapMulEquiv e u.1)) (e.apply_symm_apply y.1).symm⟩
    invFun := fun g ↦ ⟨MulOpposite.op (eH.symm.permCongr g.1.unop), by
      obtain ⟨u, hu⟩ := g.2
      have hStab : withOneMapMulEquiv e.symm u.1 ∈ schutzenbergerStab a := by
        have h := mem_schutzenbergerStab_withOneMapMulEquiv e.symm u.2
        rwa [e.symm_apply_apply] at h
      refine ⟨⟨withOneMapMulEquiv e.symm u.1, hStab⟩,
        congrArg MulOpposite.op (Equiv.ext fun x ↦ Subtype.ext ?_)⟩
      rw [coe_schutzenbergerPerm_apply, Equiv.permCongr_apply]
      change mulWithOneRight x.1 (withOneMapMulEquiv e.symm u.1) = e.symm (g.1.unop (eH x)).1
      rw [← hu, MulOpposite.unop_op, coe_schutzenbergerPerm_apply,
        ← mulWithOneRight_withOneMapMulEquiv]
      exact congrArg (mulWithOneRight · (withOneMapMulEquiv e.symm u.1))
        (e.symm_apply_apply x.1).symm⟩
    left_inv := fun g ↦ Subtype.ext (by
      change MulOpposite.op (eH.symm.permCongr (eH.permCongr g.1.unop)) = g.1
      rw [← Equiv.permCongr_symm, Equiv.symm_apply_apply, MulOpposite.op_unop])
    right_inv := fun g ↦ Subtype.ext (by
      change MulOpposite.op (eH.permCongr (eH.symm.permCongr g.1.unop)) = g.1
      rw [← Equiv.permCongr_symm, Equiv.apply_symm_apply, MulOpposite.op_unop])
    map_mul' := fun g₁ g₂ ↦ Subtype.ext (by
      change MulOpposite.op (eH.permCongr (g₂.1.unop * g₁.1.unop)) =
        MulOpposite.op (eH.permCongr g₁.1.unop) * MulOpposite.op (eH.permCongr g₂.1.unop)
      rw [← MulOpposite.op_mul, Equiv.permCongr_mul]) }

/-- Action formula for `Semigroup.schutzenbergerGroupMulEquivOfMulEquiv`. -/
@[simp, grind =] theorem schutzenbergerGroupMulEquivOfMulEquiv_apply_unop_coe (e : S ≃* T)
    (a : S) (g : SchutzenbergerGroup a) (y : greenHClass (e a)) :
    ((schutzenbergerGroupMulEquivOfMulEquiv e a g).1.unop y : T) =
      e (g.1.unop ⟨e.symm y.1, e.greenH_iff.mp (by rw [e.apply_symm_apply]; exact y.2)⟩).1 := rfl

/-- Action formula for the inverse of `Semigroup.schutzenbergerGroupMulEquivOfMulEquiv`. -/
@[simp, grind =] theorem schutzenbergerGroupMulEquivOfMulEquiv_symm_apply_unop_coe (e : S ≃* T)
    (a : S) (g : SchutzenbergerGroup (e a)) (x : greenHClass a) :
    (((schutzenbergerGroupMulEquivOfMulEquiv e a).symm g).1.unop x : S) =
      e.symm (g.1.unop ⟨e x.1, e.greenH_iff.mpr x.2⟩).1 := rfl

end MulEquivInvariance

end Semigroup

/-! ### 2. Green's Relations and Schützenberger Groups of Cancellative Monoids -/

namespace Monoid

private lemma units_closure_inter_of_isUnit_mul {M : Type*} [Monoid M]
    (hunit : ∀ x y : M, IsUnit (x * y) → IsUnit x ∧ IsUnit y)
    {X : Set M} (hX : Submonoid.closure X = ⊤) :
    Submonoid.closure (Units.val ⁻¹' X : Set Mˣ) = ⊤ := by
  let S : Submonoid M :=
    { carrier := {m : M | ∀ u : Mˣ, (u : M) = m → u ∈ Submonoid.closure (Units.val ⁻¹' X : Set Mˣ)}
      one_mem' := fun u hu ↦ by
        have h1 : u = 1 := Units.ext hu; rw [h1]; exact Submonoid.one_mem _
      mul_mem' := fun {a b} ha hb u hu ↦ by
        obtain ⟨⟨ua, hua⟩, ⟨ub, hub⟩⟩ := hunit a b ⟨u, hu⟩
        have hmul : u = ua * ub := Units.ext (by rw [hu, Units.val_mul, hua, hub])
        rw [hmul]; exact Submonoid.mul_mem _ (ha ua hua) (hb ub hub) }
  have hle : (⊤ : Submonoid M) ≤ S := by
    rw [← hX, Submonoid.closure_le]
    intro x hx u hu
    exact Submonoid.subset_closure (by rw [Set.mem_preimage, hu]; exact hx)
  rw [eq_top_iff]; intro u _; exact hle trivial u rfl

private lemma group_fg_units_of_closure {M : Type*} [Monoid M] [Monoid.FG M]
    (hclos : ∀ X : Set M, Submonoid.closure X = ⊤ →
      Submonoid.closure (Units.val ⁻¹' X : Set Mˣ) = ⊤) : Group.FG Mˣ := by
  obtain ⟨X, hX, hfin⟩ := Monoid.fg_iff.mp ‹_›
  exact Group.fg_iff.mpr ⟨Units.val ⁻¹' X,
    Subgroup.closure_eq_top_of_mclosure_eq_top (hclos X hX),
    hfin.preimage Units.val_injective.injOn⟩

section RightCancellative
variable {M : Type*} [Monoid M] [IsRightCancelMul M]

/-- In a right cancellative monoid $M$, Green's $\mathcal{L}$-relation is left multiplication by
units: $x \mathrel{\mathcal{L}} y \iff \exists u \in M^\times,\; y = u x$. -/
theorem greenL_iff_exists_unit_mul {x y : M} :
    Semigroup.GreenL x y ↔ ∃ u : Mˣ, y = (u : M) * x := by
  rw [Semigroup.greenL_monoid_iff]
  refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hab : a * b = 1 := mul_right_cancel (b := x) (by rw [mul_assoc, hb, ha, one_mul])
    have hba : b * a = 1 := mul_right_cancel (b := y) (by rw [mul_assoc, ha, hb, one_mul])
    exact ⟨⟨b, a, hba, hab⟩, hb.symm⟩
  · exact ⟨⟨(u⁻¹ : Mˣ), by rw [hu, ← mul_assoc, Units.inv_mul, one_mul]⟩, ⟨u, hu.symm⟩⟩

/-- In a right cancellative monoid $M$, the $\mathcal{L}$-class of $x$ is $M^\times x$. -/
theorem greenLClass_eq_image_units (x : M) :
    Semigroup.greenLClass x = (fun u : Mˣ ↦ (u : M) * x) '' Set.univ := by
  ext y
  rw [Semigroup.mem_greenLClass_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := greenL_iff_exists_unit_mul.mp h.symm
    exact ⟨u, Set.mem_univ _, hu.symm⟩
  · obtain ⟨u, _, hu⟩ := h
    exact (greenL_iff_exists_unit_mul.mpr ⟨u, hu.symm⟩).symm

/-- In a right cancellative monoid $M$, a product is a unit iff both factors are units (so
$M \setminus M^\times$ is a two-sided ideal). -/
theorem isUnit_mul_iff_of_isRightCancelMul {x y : M} :
    IsUnit (x * y) ↔ IsUnit x ∧ IsUnit y := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.mul hy⟩
  have hxyw : (x * y) * (u⁻¹ : Mˣ) = 1 := by rw [← hu, Units.mul_inv]
  have hwxy : (u⁻¹ : Mˣ) * (x * y) = 1 := by rw [← hu, Units.inv_mul]
  have hy_left : ((u⁻¹ : Mˣ) * x) * y = 1 := by rw [mul_assoc, hwxy]
  have hy_right : y * ((u⁻¹ : Mˣ) * x) = 1 :=
    mul_right_cancel (b := y) (by rw [mul_assoc, hy_left, mul_one, one_mul])
  have hx_right : x * (y * (u⁻¹ : Mˣ)) = 1 := by rw [← mul_assoc, hxyw]
  have hx_left : (y * (u⁻¹ : Mˣ)) * x = 1 :=
    mul_right_cancel (b := y) (by rw [mul_assoc, mul_assoc, hwxy, mul_one, one_mul])
  exact ⟨⟨⟨x, y * (u⁻¹ : Mˣ), hx_right, hx_left⟩, rfl⟩,
    ⟨⟨y, (u⁻¹ : Mˣ) * x, hy_right, hy_left⟩, rfl⟩⟩

/-- If a subset $X$ generates a right cancellative monoid $M$, then $X \cap M^\times$ generates
$M^\times$ as a monoid. -/
theorem units_closure_inter_of_isRightCancelMul {X : Set M} (hX : Submonoid.closure X = ⊤) :
    Submonoid.closure (Units.val ⁻¹' X : Set Mˣ) = ⊤ :=
  units_closure_inter_of_isUnit_mul (fun _ _ ↦ isUnit_mul_iff_of_isRightCancelMul.mp) hX

/-- The group of units of a finitely generated right cancellative monoid is finitely generated. -/
theorem group_fg_units_of_isRightCancelMul [Monoid.FG M] : Group.FG Mˣ :=
  group_fg_units_of_closure (fun _ hX ↦ units_closure_inter_of_isRightCancelMul hX)

/-- Every element of $\Lambda(H_x)$ in a right cancellative monoid acts at $x$ by left
multiplication by a unit. -/
theorem exists_unit_mul_of_leftSchutzenbergerGroup (x : M)
    (g : Semigroup.LeftSchutzenbergerGroup x) :
    ∃ u : Mˣ, (u : M) * x = (g.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 := by
  obtain ⟨u, hu⟩ := greenL_iff_exists_unit_mul.mp
    (g.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).2.greenL.symm
  exact ⟨u, hu.symm⟩

/-- Canonical injective group homomorphism $\Lambda(H_x) \to^* M^\times$ for a right cancellative
monoid $M$, sending $g \in \Lambda(H_x)$ to the unique unit $u \in M^\times$ with $u x = g(x)$. -/
noncomputable def schutzenbergerGroupToUnitsOfRightCancel (x : M) :
    Semigroup.LeftSchutzenbergerGroup x →* Mˣ where
  toFun g := Classical.choose (exists_unit_mul_of_leftSchutzenbergerGroup x g)
  map_one' := Units.ext (mul_right_cancel (b := x) (by
    rw [Classical.choose_spec (exists_unit_mul_of_leftSchutzenbergerGroup x 1), Units.val_one,
      one_mul]; rfl))
  map_mul' g₁ g₂ := by
    let u₁ : Mˣ := Classical.choose (exists_unit_mul_of_leftSchutzenbergerGroup x g₁)
    let u₂ : Mˣ := Classical.choose (exists_unit_mul_of_leftSchutzenbergerGroup x g₂)
    have hu₁ : (u₁ : M) * x = (g₁.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
      Classical.choose_spec (exists_unit_mul_of_leftSchutzenbergerGroup x g₁)
    have hu₂ : (u₂ : M) * x = (g₂.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
      Classical.choose_spec (exists_unit_mul_of_leftSchutzenbergerGroup x g₂)
    have hu₁_stab : ((u₁ : M) : WithOne M) ∈ Semigroup.leftSchutzenbergerStab x :=
      Semigroup.mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mpr (by
        change (u₁ : M) * x ∈ Semigroup.greenHClass x; rw [hu₁]
        exact (g₁.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).2)
    have hg₁_eq : g₁ = ⟨Semigroup.leftSchutzenbergerPerm x ⟨(u₁ : M), hu₁_stab⟩,
        ⟨⟨(u₁ : M), hu₁_stab⟩, rfl⟩⟩ :=
      Semigroup.leftSchutzenbergerGroup_apply_injective ⟨x, Semigroup.mem_greenHClass_self x⟩
        (Subtype.ext (by
          change (g₁.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 = (u₁ : M) * x; exact hu₁.symm))
    have hact : ((g₁ * g₂).1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 =
        ((u₁ * u₂ : Mˣ) : M) * x := by
      change (g₁.1 (g₂.1 ⟨x, Semigroup.mem_greenHClass_self x⟩)).1 = ((u₁ * u₂ : Mˣ) : M) * x
      rw [hg₁_eq]
      change (u₁ : M) * (g₂.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 = ((u₁ * u₂ : Mˣ) : M) * x
      rw [← hu₂, ← mul_assoc, Units.val_mul]
    exact Units.ext (mul_right_cancel (b := x) (by
      rw [Classical.choose_spec (exists_unit_mul_of_leftSchutzenbergerGroup x (g₁ * g₂)), hact]))

/-- Evaluation identity for `Monoid.schutzenbergerGroupToUnitsOfRightCancel` at $x$. -/
@[simp, grind =] theorem coe_schutzenbergerGroupToUnitsOfRightCancel_mul (x : M)
    (g : Semigroup.LeftSchutzenbergerGroup x) :
    (schutzenbergerGroupToUnitsOfRightCancel x g : M) * x =
      (g.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
  Classical.choose_spec (exists_unit_mul_of_leftSchutzenbergerGroup x g)

/-- `Monoid.schutzenbergerGroupToUnitsOfRightCancel` is injective. -/
theorem schutzenbergerGroupToUnitsOfRightCancel_injective (x : M) :
    Function.Injective (schutzenbergerGroupToUnitsOfRightCancel x) := fun g₁ g₂ h ↦
  Semigroup.leftSchutzenbergerGroup_apply_injective ⟨x, Semigroup.mem_greenHClass_self x⟩
    (Subtype.ext (by
      rw [← coe_schutzenbergerGroupToUnitsOfRightCancel_mul x g₁,
        ← coe_schutzenbergerGroupToUnitsOfRightCancel_mul x g₂, h]))

/-- Range characterization in terms of Green's $\mathcal{R}$-relation:
$u \in \mathrm{im}(\Lambda(H_x) \to^* M^\times) \iff u x \mathrel{\mathcal{R}} x$. -/
theorem mem_range_schutzenbergerGroupToUnitsOfRightCancel_iff_greenR (x : M) (u : Mˣ) :
    u ∈ (schutzenbergerGroupToUnitsOfRightCancel x).range ↔
      Semigroup.GreenR ((u : M) * x) x := by
  refine ⟨?_, fun hR ↦ ?_⟩
  · rintro ⟨g, rfl⟩; rw [coe_schutzenbergerGroupToUnitsOfRightCancel_mul]
    exact (g.1 ⟨x, Semigroup.mem_greenHClass_self x⟩).2.greenR
  · have hH : (u : M) * x ∈ Semigroup.greenHClass x :=
      ⟨(greenL_iff_exists_unit_mul.mpr ⟨u, rfl⟩).symm, hR⟩
    have hu_stab : ((u : M) : WithOne M) ∈ Semigroup.leftSchutzenbergerStab x :=
      Semigroup.mem_leftSchutzenbergerStab_iff_mulWithOneLeft_mem.mpr hH
    refine ⟨⟨Semigroup.leftSchutzenbergerPerm x ⟨(u : M), hu_stab⟩,
        ⟨⟨(u : M), hu_stab⟩, rfl⟩⟩, Units.ext (mul_right_cancel (b := x) (by
      rw [coe_schutzenbergerGroupToUnitsOfRightCancel_mul]; rfl))⟩

/-- Explicit existential characterization of the range of
`Monoid.schutzenbergerGroupToUnitsOfRightCancel`:
$u$ lies in the image iff $\exists p, q \in M,\; u x = x p \land x p q = x$. -/
theorem mem_range_schutzenbergerGroupToUnitsOfRightCancel_iff (x : M) (u : Mˣ) :
    u ∈ (schutzenbergerGroupToUnitsOfRightCancel x).range ↔
      ∃ p q : M, (u : M) * x = x * p ∧ x * p * q = x := by
  rw [mem_range_schutzenbergerGroupToUnitsOfRightCancel_iff_greenR,
    Semigroup.greenR_monoid_iff]
  refine ⟨fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ⟨p, q, hp.symm, by rwa [hp]⟩,
    fun ⟨p, q, hp, hq⟩ ↦ ⟨⟨p, hp.symm⟩, ⟨q, by rwa [hp]⟩⟩⟩

/-- For a right cancellative monoid $M$, the Schützenberger group $\Gamma(H_x)$ is isomorphic to
the subgroup $\{u \in M^\times \mid u x \mathrel{\mathcal{R}} x\} \le M^\times$. -/
noncomputable def schutzenbergerGroupMulEquivSubgroupUnitsOfRightCancel (x : M) :
    Semigroup.SchutzenbergerGroup x ≃*
      (schutzenbergerGroupToUnitsOfRightCancel x).range :=
  (Semigroup.leftSchutzenbergerGroupMulEquivRight x).symm.trans
    (MonoidHom.ofInjective (schutzenbergerGroupToUnitsOfRightCancel_injective x))

/-- Action identity for `Monoid.schutzenbergerGroupMulEquivSubgroupUnitsOfRightCancel`. -/
@[simp, grind =] theorem coe_schutzenbergerGroupEquivUnits_rc_mul (x : M)
    (r : Semigroup.SchutzenbergerGroup x) :
    ((schutzenbergerGroupMulEquivSubgroupUnitsOfRightCancel x r : Mˣ) : M) * x =
      (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 := by
  change (schutzenbergerGroupToUnitsOfRightCancel x
      ((Semigroup.leftSchutzenbergerGroupMulEquivRight x).symm r) : M) * x =
    (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1
  rw [coe_schutzenbergerGroupToUnitsOfRightCancel_mul,
    Semigroup.leftSchutzenbergerGroupMulEquivRight_symm_apply]

end RightCancellative

section LeftCancellative
variable {M : Type*} [Monoid M] [IsLeftCancelMul M]

/-- In a left cancellative monoid $M$, Green's $\mathcal{R}$-relation is right multiplication by
units: $x \mathrel{\mathcal{R}} y \iff \exists u \in M^\times,\; y = x u$. -/
theorem greenR_iff_exists_mul_unit {x y : M} :
    Semigroup.GreenR x y ↔ ∃ u : Mˣ, y = x * (u : M) := by
  rw [Semigroup.greenR_monoid_iff]
  refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hba : b * a = 1 := mul_left_cancel (a := x) (by rw [← mul_assoc, hb, ha, mul_one])
    have hab : a * b = 1 := mul_left_cancel (a := y) (by rw [← mul_assoc, ha, hb, mul_one])
    exact ⟨⟨b, a, hba, hab⟩, hb.symm⟩
  · exact ⟨⟨(u⁻¹ : Mˣ), by rw [hu, mul_assoc, Units.mul_inv, mul_one]⟩, ⟨u, hu.symm⟩⟩

/-- In a left cancellative monoid $M$, the $\mathcal{R}$-class of $x$ is $x M^\times$. -/
theorem greenRClass_eq_image_units (x : M) :
    Semigroup.greenRClass x = (fun u : Mˣ ↦ x * (u : M)) '' Set.univ := by
  ext y
  rw [Semigroup.mem_greenRClass_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨u, hu⟩ := greenR_iff_exists_mul_unit.mp h.symm
    exact ⟨u, Set.mem_univ _, hu.symm⟩
  · obtain ⟨u, _, hu⟩ := h
    exact (greenR_iff_exists_mul_unit.mpr ⟨u, hu.symm⟩).symm

/-- In a left cancellative monoid $M$, a product is a unit iff both factors are units (so
$M \setminus M^\times$ is a two-sided ideal). -/
theorem isUnit_mul_iff_of_isLeftCancelMul {x y : M} :
    IsUnit (x * y) ↔ IsUnit x ∧ IsUnit y := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨hx, hy⟩ ↦ hx.mul hy⟩
  have hxyw : (x * y) * (u⁻¹ : Mˣ) = 1 := by rw [← hu, Units.mul_inv]
  have hwxy : (u⁻¹ : Mˣ) * (x * y) = 1 := by rw [← hu, Units.inv_mul]
  have hx_right : x * (y * (u⁻¹ : Mˣ)) = 1 := by rw [← mul_assoc, hxyw]
  have hx_left : (y * (u⁻¹ : Mˣ)) * x = 1 :=
    mul_left_cancel (a := x) (by rw [← mul_assoc, hx_right, one_mul, mul_one])
  have hy_left : ((u⁻¹ : Mˣ) * x) * y = 1 := by rw [mul_assoc, hwxy]
  have hy_right : y * ((u⁻¹ : Mˣ) * x) = 1 :=
    mul_left_cancel (a := x) (by rw [← mul_assoc, ← mul_assoc, hxyw, one_mul, mul_one])
  exact ⟨⟨⟨x, y * (u⁻¹ : Mˣ), hx_right, hx_left⟩, rfl⟩,
    ⟨⟨y, (u⁻¹ : Mˣ) * x, hy_right, hy_left⟩, rfl⟩⟩

/-- If a subset $X$ generates a left cancellative monoid $M$, then $X \cap M^\times$ generates
$M^\times$ as a monoid. -/
theorem units_closure_inter_of_isLeftCancelMul {X : Set M} (hX : Submonoid.closure X = ⊤) :
    Submonoid.closure (Units.val ⁻¹' X : Set Mˣ) = ⊤ :=
  units_closure_inter_of_isUnit_mul (fun _ _ ↦ isUnit_mul_iff_of_isLeftCancelMul.mp) hX

/-- The group of units of a finitely generated left cancellative monoid is finitely generated. -/
theorem group_fg_units_of_isLeftCancelMul [Monoid.FG M] : Group.FG Mˣ :=
  group_fg_units_of_closure (fun _ hX ↦ units_closure_inter_of_isLeftCancelMul hX)

/-- Every element of $\Gamma(H_x)$ in a left cancellative monoid acts at $x$ by right
multiplication by a unit. -/
theorem exists_mul_unit_of_schutzenbergerGroup (x : M)
    (r : Semigroup.SchutzenbergerGroup x) :
    ∃ u : Mˣ, x * (u : M) = (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 := by
  obtain ⟨u, hu⟩ := greenR_iff_exists_mul_unit.mp
    (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).2.greenR.symm
  exact ⟨u, hu.symm⟩

/-- Canonical injective group homomorphism $\Gamma(H_x) \to^* M^\times$ for a left cancellative
monoid $M$, sending $r \in \Gamma(H_x)$ to the unique unit $u \in M^\times$ with
$x u = r^{\mathrm{unop}}(x)$. -/
noncomputable def schutzenbergerGroupToUnitsOfLeftCancel (x : M) :
    Semigroup.SchutzenbergerGroup x →* Mˣ where
  toFun r := Classical.choose (exists_mul_unit_of_schutzenbergerGroup x r)
  map_one' := Units.ext (mul_left_cancel (a := x) (by
    rw [Classical.choose_spec (exists_mul_unit_of_schutzenbergerGroup x 1), Units.val_one, mul_one]
    rfl))
  map_mul' r₁ r₂ := by
    let u₁ : Mˣ := Classical.choose (exists_mul_unit_of_schutzenbergerGroup x r₁)
    let u₂ : Mˣ := Classical.choose (exists_mul_unit_of_schutzenbergerGroup x r₂)
    have hu₁ : x * (u₁ : M) = (r₁.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
      Classical.choose_spec (exists_mul_unit_of_schutzenbergerGroup x r₁)
    have hu₂ : x * (u₂ : M) = (r₂.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
      Classical.choose_spec (exists_mul_unit_of_schutzenbergerGroup x r₂)
    have hu₂_stab : ((u₂ : M) : WithOne M) ∈ Semigroup.schutzenbergerStab x :=
      Semigroup.mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr (by
        change x * (u₂ : M) ∈ Semigroup.greenHClass x; rw [hu₂]
        exact (r₂.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).2)
    have hr₂_eq : r₂ = ⟨MulOpposite.op (Semigroup.schutzenbergerPerm x ⟨(u₂ : M), hu₂_stab⟩),
        ⟨⟨(u₂ : M), hu₂_stab⟩, rfl⟩⟩ :=
      Semigroup.schutzenbergerGroup_apply_injective ⟨x, Semigroup.mem_greenHClass_self x⟩
        (Subtype.ext (by
          change (r₂.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 = x * (u₂ : M)
          exact hu₂.symm))
    have hact : ((r₁ * r₂).1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 =
        x * ((u₁ * u₂ : Mˣ) : M) := by
      change (r₂.1.unop (r₁.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩)).1 =
        x * ((u₁ * u₂ : Mˣ) : M)
      rw [hr₂_eq]
      change (r₁.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 * (u₂ : M) =
        x * ((u₁ * u₂ : Mˣ) : M)
      rw [← hu₁, mul_assoc, Units.val_mul]
    exact Units.ext (mul_left_cancel (a := x) (by
      rw [Classical.choose_spec (exists_mul_unit_of_schutzenbergerGroup x (r₁ * r₂)), hact]))

/-- Evaluation identity for `Monoid.schutzenbergerGroupToUnitsOfLeftCancel` at $x$. -/
@[simp, grind =] theorem mul_coe_schutzenbergerGroupToUnitsOfLeftCancel (x : M)
    (r : Semigroup.SchutzenbergerGroup x) :
    x * (schutzenbergerGroupToUnitsOfLeftCancel x r : M) =
      (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
  Classical.choose_spec (exists_mul_unit_of_schutzenbergerGroup x r)

/-- `Monoid.schutzenbergerGroupToUnitsOfLeftCancel` is injective. -/
theorem schutzenbergerGroupToUnitsOfLeftCancel_injective (x : M) :
    Function.Injective (schutzenbergerGroupToUnitsOfLeftCancel x) := fun r₁ r₂ h ↦
  Semigroup.schutzenbergerGroup_apply_injective ⟨x, Semigroup.mem_greenHClass_self x⟩
    (Subtype.ext (by
      rw [← mul_coe_schutzenbergerGroupToUnitsOfLeftCancel x r₁,
        ← mul_coe_schutzenbergerGroupToUnitsOfLeftCancel x r₂, h]))

/-- Range characterization in terms of Green's $\mathcal{L}$-relation:
$u \in \mathrm{im}(\Gamma(H_x) \to^* M^\times) \iff x u \mathrel{\mathcal{L}} x$. -/
theorem mem_range_schutzenbergerGroupToUnitsOfLeftCancel_iff_greenL (x : M) (u : Mˣ) :
    u ∈ (schutzenbergerGroupToUnitsOfLeftCancel x).range ↔
      Semigroup.GreenL (x * (u : M)) x := by
  refine ⟨?_, fun hL ↦ ?_⟩
  · rintro ⟨r, rfl⟩; rw [mul_coe_schutzenbergerGroupToUnitsOfLeftCancel]
    exact (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).2.greenL
  · have hH : x * (u : M) ∈ Semigroup.greenHClass x :=
      ⟨hL, (greenR_iff_exists_mul_unit.mpr ⟨u, rfl⟩).symm⟩
    have hu_stab : ((u : M) : WithOne M) ∈ Semigroup.schutzenbergerStab x :=
      Semigroup.mem_schutzenbergerStab_iff_mulWithOneRight_mem.mpr hH
    refine ⟨⟨MulOpposite.op (Semigroup.schutzenbergerPerm x ⟨(u : M), hu_stab⟩),
        ⟨⟨(u : M), hu_stab⟩, rfl⟩⟩, Units.ext (mul_left_cancel (a := x) (by
      rw [mul_coe_schutzenbergerGroupToUnitsOfLeftCancel]; rfl))⟩

/-- Explicit existential characterization of the range of
`Monoid.schutzenbergerGroupToUnitsOfLeftCancel`:
$u$ lies in the image iff $\exists p, q \in M,\; x u = p x \land q p x = x$. -/
theorem mem_range_schutzenbergerGroupToUnitsOfLeftCancel_iff (x : M) (u : Mˣ) :
    u ∈ (schutzenbergerGroupToUnitsOfLeftCancel x).range ↔
      ∃ p q : M, x * (u : M) = p * x ∧ q * p * x = x := by
  rw [mem_range_schutzenbergerGroupToUnitsOfLeftCancel_iff_greenL,
    Semigroup.greenL_monoid_iff]
  refine ⟨fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ⟨p, q, hp.symm, by rw [mul_assoc, hp, hq]⟩,
    fun ⟨p, q, hp, hq⟩ ↦ ⟨⟨p, hp.symm⟩, ⟨q, by rw [hp, ← mul_assoc, hq]⟩⟩⟩

/-- For a left cancellative monoid $M$, the Schützenberger group $\Gamma(H_x)$ is isomorphic to
the subgroup $\{u \in M^\times \mid x u \mathrel{\mathcal{L}} x\} \le M^\times$. -/
noncomputable def schutzenbergerGroupMulEquivSubgroupUnitsOfLeftCancel (x : M) :
    Semigroup.SchutzenbergerGroup x ≃*
      (schutzenbergerGroupToUnitsOfLeftCancel x).range :=
  MonoidHom.ofInjective (schutzenbergerGroupToUnitsOfLeftCancel_injective x)

/-- Action identity for `Monoid.schutzenbergerGroupMulEquivSubgroupUnitsOfLeftCancel`. -/
@[simp, grind =] theorem mul_coe_schutzenbergerGroupEquivUnits_lc (x : M)
    (r : Semigroup.SchutzenbergerGroup x) :
    x * ((schutzenbergerGroupMulEquivSubgroupUnitsOfLeftCancel x r : Mˣ) : M) =
      (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 :=
  mul_coe_schutzenbergerGroupToUnitsOfLeftCancel x r

end LeftCancellative

section TwoSidedCancellative
variable {M : Type*} [Monoid M] [IsCancelMul M]

/-- In a two-sided cancellative monoid $M$, the $\mathcal{H}$-class of $x$ is
$M^\times x \cap x M^\times$. -/
theorem greenHClass_eq_inter_units (x : M) :
    Semigroup.greenHClass x =
      ((fun u : Mˣ ↦ (u : M) * x) '' Set.univ) ∩ ((fun u : Mˣ ↦ x * (u : M)) '' Set.univ) := by
  ext y
  rw [Set.mem_inter_iff, ← greenLClass_eq_image_units x, ← greenRClass_eq_image_units x]
  exact Iff.rfl

/-- In a two-sided cancellative monoid $M$, the $\mathcal{D}$-class of $x$ is the double coset
$M^\times x M^\times$. -/
theorem greenDClass_eq_units_mul_units (x : M) :
    Semigroup.greenDClass x = {y : M | ∃ u v : Mˣ, y = (u : M) * x * (v : M)} := by
  ext y
  rw [Semigroup.mem_greenDClass_iff, Semigroup.greenD_iff]
  refine ⟨fun ⟨c, hyc, hcx⟩ ↦ ?_, fun ⟨u, v, huv⟩ ↦ ?_⟩
  · obtain ⟨v, hv⟩ := greenR_iff_exists_mul_unit.mp hcx.symm
    obtain ⟨u, hu⟩ := greenL_iff_exists_unit_mul.mp hyc.symm
    exact ⟨u, v, by rw [hu, hv, mul_assoc]⟩
  · refine ⟨x * (v : M), (greenL_iff_exists_unit_mul.mpr ⟨u, by rw [huv, mul_assoc]⟩).symm,
      (greenR_iff_exists_mul_unit.mpr ⟨v, rfl⟩).symm⟩

end TwoSidedCancellative

section GroupEmbeddable
variable {M G : Type*} [Monoid M] [Group G]

/-- Image of the group of units $M^\times$ under a monoid homomorphism $\iota : M \to^* G$, as a
`Subgroup G`. -/
def unitsImageSubgroup (ι : M →* G) : Subgroup G := (ι.comp (Units.coeHom M)).range

lemma unitsImageSubgroup_def (ι : M →* G) :
    unitsImageSubgroup ι = (ι.comp (Units.coeHom M)).range := rfl

@[simp, grind =] theorem mem_unitsImageSubgroup_iff {ι : M →* G} {g : G} :
    g ∈ unitsImageSubgroup ι ↔ ∃ u : Mˣ, ι (u : M) = g := Iff.rfl

/-- Explicit membership characterization of the conjugate-intersection subgroup
$\iota(M^\times) \cap \iota(x)^{-1} \iota(M^\times) \iota(x) \le G$. -/
theorem mem_unitsImageSubgroup_inf_conj_iff (ι : M →* G) (x : M) {g : G} :
    g ∈ unitsImageSubgroup ι ⊓ (unitsImageSubgroup ι).comap (MulAut.conj (ι x) : G →* G) ↔
      g ∈ unitsImageSubgroup ι ∧ ∃ u ∈ unitsImageSubgroup ι, g = (ι x)⁻¹ * u * ι x := by
  rw [Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_ofClass, MulAut.conj_apply]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨ι x * g * (ι x)⁻¹, h, by simp only [mul_assoc,
    inv_mul_cancel_left, inv_mul_cancel, mul_one]⟩, ?_⟩
  rintro ⟨u, hu, rfl⟩
  simpa only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] using hu

/-- A monoid admitting an injective monoid homomorphism into a group is two-sided cancellative. -/
theorem isCancelMul_of_injective_group (ι : M →* G) (hι : Function.Injective ι) :
    IsCancelMul M :=
  { mul_left_cancel := fun a b c h ↦ hι (mul_left_cancel (a := ι a) (by
      rw [← map_mul, ← map_mul]; exact congrArg ι h))
    mul_right_cancel := fun a b c h ↦ hι (mul_right_cancel (b := ι a) (by
      rw [← map_mul, ← map_mul]; exact congrArg ι h)) }

/-- For a monoid $M$ embedding via $\iota : M \to^* G$ into a group $G$, the Schützenberger group
$\Gamma(H_x)$ is isomorphic to $\iota(M^\times) \cap \iota(x)^{-1} \iota(M^\times) \iota(x)$. -/
noncomputable def schutzenbergerGroupMulEquivConjInter (ι : M →* G) (hι : Function.Injective ι)
    (x : M) :
    Semigroup.SchutzenbergerGroup x ≃*
      ↥(unitsImageSubgroup ι ⊓ (unitsImageSubgroup ι).comap (MulAut.conj (ι x) : G →* G)) := by
  have := isCancelMul_of_injective_group ι hι
  let φ : Semigroup.SchutzenbergerGroup x →* G :=
    (ι.comp (Units.coeHom M)).comp (schutzenbergerGroupToUnitsOfLeftCancel x)
  have hφ_inj : Function.Injective φ :=
    hι.comp (Units.val_injective.comp (schutzenbergerGroupToUnitsOfLeftCancel_injective x))
  have hrange : φ.range =
      unitsImageSubgroup ι ⊓ (unitsImageSubgroup ι).comap (MulAut.conj (ι x) : G →* G) := by
    ext g
    rw [MonoidHom.mem_range, Subgroup.mem_inf, Subgroup.mem_comap, MonoidHom.coe_ofClass,
      MulAut.conj_apply, mem_unitsImageSubgroup_iff, mem_unitsImageSubgroup_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨r, rfl⟩
      let v : Mˣ := schutzenbergerGroupToUnitsOfLeftCancel x r
      have hL : Semigroup.GreenL (x * (v : M)) x :=
        (mem_range_schutzenbergerGroupToUnitsOfLeftCancel_iff_greenL x v).mp ⟨r, rfl⟩
      obtain ⟨u, hu⟩ := greenL_iff_exists_unit_mul.mp hL.symm
      refine ⟨⟨v, rfl⟩, ⟨u, ?_⟩⟩
      change ι (u : M) = ι x * ι (v : M) * (ι x)⁻¹
      have hmul : ι x * ι (v : M) = ι (u : M) * ι x := by rw [← map_mul, ← map_mul, hu]
      rw [hmul, mul_inv_cancel_right]
    · rintro ⟨⟨v, rfl⟩, ⟨u, hu⟩⟩
      have hEq : x * (v : M) = (u : M) * x :=
        hι (by rw [map_mul, map_mul, hu, inv_mul_cancel_right])
      obtain ⟨r, hr⟩ :=
        (mem_range_schutzenbergerGroupToUnitsOfLeftCancel_iff_greenL x v).mpr
          (greenL_iff_exists_unit_mul.mpr ⟨u, hEq⟩).symm
      exact ⟨r, by change ι (schutzenbergerGroupToUnitsOfLeftCancel x r : M) = ι (v : M)
                   rw [hr]⟩
  exact (MonoidHom.ofInjective hφ_inj).trans (MulEquiv.subgroupCongr hrange)

@[simp, grind =] theorem mul_coe_schutzenbergerGroupMulEquivConjInter (ι : M →* G)
    (hι : Function.Injective ι) (x : M) (r : Semigroup.SchutzenbergerGroup x) :
    ι x * (schutzenbergerGroupMulEquivConjInter ι hι x r : G) =
      ι (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1 := by
  have := isCancelMul_of_injective_group ι hι
  change ι x * ι (schutzenbergerGroupToUnitsOfLeftCancel x r : M) =
    ι (r.1.unop ⟨x, Semigroup.mem_greenHClass_self x⟩).1
  rw [← map_mul, mul_coe_schutzenbergerGroupToUnitsOfLeftCancel]

end GroupEmbeddable

end Monoid

/-! ### 3. Right Units of the Inverse Hull and Group of Units of Right Units -/

namespace LeftAmple
open Semigroup InverseSemigroup

section RightCancelInverseHull
variable {M : Type*} [Monoid M] [IsRightCancelMul M]

/-- An element of the inverse hull $\Sigma(M)$ of a right cancellative monoid $M$ is a right unit
of $\Sigma(M)$ if and only if it lies in the image of $\theta_{\Sigma} : M \to^* \Sigma(M)$. -/
theorem mem_rightUnitSubmonoid_inverseHull_iff
    {f : InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M)} :
    f ∈ Monoid.rightUnitSubmonoid (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M)) ↔
      f ∈ MonoidHom.mrange (thetaHullMonoidHom (Semigroup.isLeftAmple_of_isRightCancelMul M)) := by
  let hM := Semigroup.isLeftAmple_of_isRightCancelMul M
  refine ⟨fun hf ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ thetaHull_mem_rightUnitSubmonoid_of_isRightCancelMul a⟩
  have hdom : (f : PartialPerm M).dom = Set.univ := by
    have hR : GreenR (f : PartialPerm M) 1 :=
      (InverseSubsemigroup.greenR_subtype_iff (T := inverseHullSubsemigroup hM)).mp hf
    rwa [PartialPerm.greenR_iff_dom_eq, PartialPerm.dom_one] at hR
  obtain ⟨a, ha⟩ := PartialPerm.mem_dom_iff.mp (hdom ▸ Set.mem_univ (1 : M))
  have hprt := isPartialRightTranslation_of_mem_inverseHull hM f
  refine ⟨a, Subtype.ext (PartialPerm.ext_mem_iff fun x y ↦ ?_)⟩
  have hxa : x * a ∈ (f : PartialPerm M).toPEquiv x := by
    simpa only [mul_one] using hprt x 1 a ha
  rw [thetaHullMonoidHom_apply, thetaHull_apply_val, mem_toPEquiv_rho_iff,
    Semigroup.plus_eq_one_of_isRightCancelMul]
  have hx_mem : x ∈ leftIdeal (1 : M) := ⟨x, (mul_one x).symm⟩
  simp only [hx_mem, true_and, Option.mem_def, Option.mem_def.mp hxa, Option.some.injEq, eq_comm]

variable (M) in
/-- The right-unit submonoid $R_1(\Sigma(M))$ of the inverse hull of a right cancellative monoid
$M$ coincides with the image of $\theta_{\Sigma} : M \to^* \Sigma(M)$. -/
theorem rightUnitSubmonoid_inverseHull_eq_mrange :
    Monoid.rightUnitSubmonoid (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M)) =
      MonoidHom.mrange (thetaHullMonoidHom (Semigroup.isLeftAmple_of_isRightCancelMul M)) :=
  Submonoid.ext fun _ ↦ mem_rightUnitSubmonoid_inverseHull_iff

variable (M) in
/-- Canonical monoid isomorphism $M \simeq^* R_1(\Sigma(M))$ between a right cancellative monoid
$M$ and the right-unit submonoid of its inverse hull $\Sigma(M)$. -/
noncomputable def mulEquivRightUnitSubmonoidInverseHull :
    M ≃* Monoid.rightUnitSubmonoid
      (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M)) :=
  MulEquiv.ofBijective
    ({ toFun := fun a ↦ ⟨thetaHullMonoidHom _ a,
          thetaHull_mem_rightUnitSubmonoid_of_isRightCancelMul a⟩
       map_one' := Subtype.ext (map_one _)
       map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b) } : M →* _)
    ⟨fun _ _ h ↦ thetaHullMonoidHom_injective _ (congrArg Subtype.val h),
      fun ⟨_, hf⟩ ↦ let ⟨a, ha⟩ := mem_rightUnitSubmonoid_inverseHull_iff.mp hf
        ⟨a, Subtype.ext ha⟩⟩

@[simp, grind =] theorem coe_mulEquivRightUnitSubmonoidInverseHull_apply (a : M) :
    ((mulEquivRightUnitSubmonoidInverseHull M a :
        InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M))) =
      thetaHullMonoidHom (Semigroup.isLeftAmple_of_isRightCancelMul M) a := rfl

@[simp, grind =] theorem thetaHullMonoidHom_mulEquivRightUnitSubmonoidInverseHull_symm
    (f : Monoid.rightUnitSubmonoid
      (InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul M))) :
    thetaHull (Semigroup.isLeftAmple_of_isRightCancelMul M)
        ((mulEquivRightUnitSubmonoidInverseHull M).symm f) = f.1 :=
  congrArg Subtype.val ((mulEquivRightUnitSubmonoidInverseHull M).apply_symm_apply f)

end RightCancelInverseHull
end LeftAmple

namespace Monoid

/-- For any monoid $M$, the group of units $M^\times$ is canonically isomorphic to the group of
units $(R_1(M))^\times$ of the right-unit submonoid $R_1(M)$. -/
def unitsMulEquivRightUnitSubmonoidUnits (M : Type*) [Monoid M] :
    Mˣ ≃* (rightUnitSubmonoid M)ˣ where
  toFun u :=
    { val := ⟨(u : M), mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨(u⁻¹ : Mˣ), u.mul_inv⟩⟩
      inv := ⟨(u⁻¹ : Mˣ), mem_rightUnitSubmonoid_iff_exists_mul_eq_one.mpr ⟨(u : M), u.inv_mul⟩⟩
      val_inv := Subtype.ext u.mul_inv
      inv_val := Subtype.ext u.inv_mul }
  invFun v := Units.map (rightUnitSubmonoid M).subtype v
  left_inv _ := Units.ext rfl
  right_inv _ := Units.ext (Subtype.ext rfl)
  map_mul' _ _ := Units.ext (Subtype.ext rfl)

@[simp, grind =] theorem coe_unitsMulEquivRightUnitSubmonoidUnits_apply {M : Type*} [Monoid M]
    (u : Mˣ) :
    (((unitsMulEquivRightUnitSubmonoidUnits M u : rightUnitSubmonoid M) : M)) = (u : M) := rfl

@[simp, grind =] theorem coe_unitsMulEquivRightUnitSubmonoidUnits_symm_apply {M : Type*} [Monoid M]
    (v : (rightUnitSubmonoid M)ˣ) :
    ((unitsMulEquivRightUnitSubmonoidUnits M).symm v : M) = (v : rightUnitSubmonoid M).1 := rfl

/-! ### 4. Concrete Examples -/

section Witnesses
open Multiplicative

/-- On `Multiplicative ℕ`, the left Schützenberger group of `ofAdd 1` is trivial (while
`Multiplicative ℕ` is nontrivial and right cancellative). -/
theorem subsingleton_leftSchutzenbergerGroup_multiplicative_nat :
    Subsingleton (Semigroup.LeftSchutzenbergerGroup (ofAdd (1 : ℕ))) := by
  refine ⟨fun g₁ g₂ ↦ ?_⟩
  have h1 := Semigroup.subsingleton_schutzenbergerGroup_multiplicative_nat_one.1
  let e := Semigroup.leftSchutzenbergerGroupMulEquivRight (ofAdd (1 : ℕ))
  exact e.injective (h1.elim (e g₁) (e g₂))

/-- On `Multiplicative ℤ`, the left Schützenberger group of `ofAdd 1` is nontrivial (and embeds
into `(Multiplicative ℤ)ˣ`). -/
theorem nontrivial_leftSchutzenbergerGroup_multiplicative_int :
    Nontrivial (Semigroup.LeftSchutzenbergerGroup (ofAdd (1 : ℤ))) := by
  let u : (Multiplicative ℤ)ˣ :=
    ⟨ofAdd 1, ofAdd (-1), by rw [← ofAdd_add]; rfl, by rw [← ofAdd_add]; rfl⟩
  obtain ⟨g, hg⟩ := (mem_range_schutzenbergerGroupToUnitsOfRightCancel_iff_greenR
      (ofAdd (1 : ℤ)) u).mpr (Semigroup.Group.greenH _ _).greenR
  refine ⟨⟨g, 1, fun h ↦ ?_⟩⟩
  rw [h, map_one] at hg
  have h1 : (1 : ℤ) = 0 := congrArg (toAdd ∘ Units.val) hg.symm; omega

/-- On `Multiplicative ℤ`, the unit group is finitely generated and the unit group of the
right-unit submonoid is nontrivial. -/
theorem exists_nontrivial_fg_units_rightUnitSubmonoid :
    Group.FG (Multiplicative ℤ)ˣ ∧
      Nontrivial ((rightUnitSubmonoid (Multiplicative ℤ))ˣ) := by
  refine ⟨group_fg_units_of_isRightCancelMul, ?_⟩
  let u : (Multiplicative ℤ)ˣ :=
    ⟨ofAdd 1, ofAdd (-1), by rw [← ofAdd_add]; rfl, by rw [← ofAdd_add]; rfl⟩
  let e := unitsMulEquivRightUnitSubmonoidUnits (Multiplicative ℤ)
  refine ⟨⟨e u, e 1, fun h ↦ ?_⟩⟩
  have h1 : (1 : ℤ) = 0 := congrArg (toAdd ∘ Units.val) (e.injective h); omega

/-- On `Multiplicative ℤ` via the identity homomorphism, the conjugate-intersection subgroup in
`Monoid.schutzenbergerGroupMulEquivConjInter` is nontrivial. -/
theorem nontrivial_unitsImageSubgroup_inf_conj_int :
    Nontrivial ↥(unitsImageSubgroup (MonoidHom.id (Multiplicative ℤ)) ⊓
      (unitsImageSubgroup (MonoidHom.id (Multiplicative ℤ))).comap
        (MulAut.conj (MonoidHom.id (Multiplicative ℤ) (ofAdd (1 : ℤ))) :
          Multiplicative ℤ →* Multiplicative ℤ)) := by
  let e := schutzenbergerGroupMulEquivConjInter (MonoidHom.id (Multiplicative ℤ))
    Function.injective_id (ofAdd (1 : ℤ))
  let eL := Semigroup.leftSchutzenbergerGroupMulEquivRight (ofAdd (1 : ℤ))
  obtain ⟨g₁, g₂, hne⟩ := nontrivial_leftSchutzenbergerGroup_multiplicative_int
  exact ⟨⟨e (eL g₁), e (eL g₂), fun h ↦ hne (eL.injective (e.injective h))⟩⟩

/-- Concrete `[Nontrivial]` witness for `LeftAmple.mulEquivRightUnitSubmonoidInverseHull` on
`Multiplicative ℕ`. -/
theorem nontrivial_rightUnitSubmonoid_inverseHull_mulNat :
    Nontrivial (rightUnitSubmonoid
      (LeftAmple.InverseHull (Semigroup.isLeftAmple_of_isRightCancelMul (Multiplicative ℕ)))) := by
  let e := LeftAmple.mulEquivRightUnitSubmonoidInverseHull (Multiplicative ℕ)
  refine ⟨⟨e (ofAdd 0), e (ofAdd 1), fun h ↦ ?_⟩⟩
  have h01 : (0 : ℕ) = 1 := congrArg toAdd (e.injective h); omega

/-- Negative `[Nontrivial]` sharpness witness on `Semigroup.BicyclicMonoid`: `p * q = 1` is a
unit, yet neither `p` nor `q` is a unit, demonstrating that right (and left) cancellativity is
essential in `Monoid.isUnit_mul_iff_of_isRightCancelMul` and
`Monoid.isUnit_mul_iff_of_isLeftCancelMul`. -/
theorem isUnit_p_mul_q_and_not_isUnit_bicyclic :
    IsUnit (Semigroup.BicyclicMonoid.p * Semigroup.BicyclicMonoid.q) ∧
      ¬ IsUnit Semigroup.BicyclicMonoid.p ∧ ¬ IsUnit Semigroup.BicyclicMonoid.q :=
  open Semigroup.BicyclicMonoid in by
  refine ⟨by rw [p_mul_q]; exact isUnit_one, ?_, ?_⟩
  · rintro ⟨u, hu⟩
    have hvu : (u⁻¹ : Semigroup.BicyclicMonoidˣ) = q := by
      calc ((u⁻¹ : Semigroup.BicyclicMonoidˣ) : Semigroup.BicyclicMonoid)
          = (u⁻¹ : Semigroup.BicyclicMonoidˣ) * (p * q) := by rw [p_mul_q, mul_one]
        _ = ((u⁻¹ : Semigroup.BicyclicMonoidˣ) * (u : Semigroup.BicyclicMonoid)) * q := by
            rw [← hu, mul_assoc]
        _ = q := by rw [Units.inv_mul, one_mul]
    exact q_mul_p_ne_one (by rw [← hvu, ← hu, Units.inv_mul])
  · rintro ⟨u, hu⟩
    have hvu : (u⁻¹ : Semigroup.BicyclicMonoidˣ) = p := by
      calc ((u⁻¹ : Semigroup.BicyclicMonoidˣ) : Semigroup.BicyclicMonoid)
          = (p * q) * (u⁻¹ : Semigroup.BicyclicMonoidˣ) := by rw [p_mul_q, one_mul]
        _ = p * ((u : Semigroup.BicyclicMonoid) * (u⁻¹ : Semigroup.BicyclicMonoidˣ)) := by
            rw [← hu, mul_assoc]
        _ = p := by rw [Units.mul_inv, mul_one]
    exact q_mul_p_ne_one (by rw [← hvu, ← hu, Units.mul_inv])

/-- Negative `[Nontrivial]` witness: `Semigroup.BicyclicMonoid` is neither right cancellative nor
left cancellative. -/
theorem not_isRightCancelMul_and_not_isLeftCancelMul_bicyclic :
    ¬ IsRightCancelMul Semigroup.BicyclicMonoid ∧ ¬ IsLeftCancelMul Semigroup.BicyclicMonoid :=
  ⟨fun _ ↦ isUnit_p_mul_q_and_not_isUnit_bicyclic.2.1
      (isUnit_mul_iff_of_isRightCancelMul.mp isUnit_p_mul_q_and_not_isUnit_bicyclic.1).1,
   fun _ ↦ isUnit_p_mul_q_and_not_isUnit_bicyclic.2.2
      (isUnit_mul_iff_of_isLeftCancelMul.mp isUnit_p_mul_q_and_not_isUnit_bicyclic.1).2⟩

end Witnesses

end Monoid
