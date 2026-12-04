module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-!
# Jannsen's Continuous Étale Cohomology Mittag-Leffler Sequence on S-Integers

For a projective tower $(A_r, f_r)_{r \in \mathbb{N}}$ of additive groups, Jannsen's shift map
$\Delta(x)_r = x_r - f_r(x_{r+1})$ realizes $\varprojlim_r A_r = \ker \Delta$ and
$R^1\varprojlim_r A_r = \mathrm{coker}\,\Delta$ (U. Jannsen, 1988, and J. Tate, 1976). We prove
the six-term derived-limit sequence, Mittag-Leffler and finite-level vanishing, the homotopy-limit
collapse over $\mathrm{Spec}\,\mathcal{O}_{F,S}$, two finite ground models, and $\mathbb{Z}^2$
sharpness.
-/

namespace AlgebraicGeometry.EtaleCohomology.JannsenMittagLeffler

@[expose] public section

universe u

/-! ### 1. Projective Towers, Shift Maps, and the Derived Limit `R¹ lim` -/

section ProjectiveTowers

/-- Indexed projective tower `(A_r, f_r : A_{r+1} →+ A_r)_{r ∈ ℕ}` of additive groups. -/
structure ProjectiveTower : Type (u + 1) where
  /-- The additive group `A_r` at tower level `r : ℕ`. -/
  level : ℕ → Type u
  /-- The additive commutative group instance on `level r` for each `r : ℕ`. -/
  [grp : ∀ r, AddCommGroup (level r)]
  /-- The single-step transition homomorphism `A_{r+1} →+ A_r` at level `r : ℕ`. -/
  trans : ∀ r, level (r + 1) →+ level r
/-- Scoped additive commutative group instance on each level of a `ProjectiveTower`. -/
scoped instance instTowerGrp (T : ProjectiveTower.{u}) (r : ℕ) : AddCommGroup (T.level r) := T.grp r
/-- Multi-step transition homomorphism `A_s →+ A_r` for `r ≤ s`, defined by iterating `T.trans`. -/
def transLe (T : ProjectiveTower.{u}) (r : ℕ) : ∀ (s : ℕ), r ≤ s → (T.level s →+ T.level r)
  | 0, hrs => by
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs
    exact AddMonoidHom.id (T.level 0)
  | s + 1, hrs =>
    if h : r ≤ s then (transLe T r s h).comp (T.trans s)
    else by
      obtain rfl : r = s + 1 := Nat.le_antisymm hrs (Nat.gt_of_not_le h)
      exact AddMonoidHom.id (T.level (s + 1))
/-- At equal indices `r = r`, `transLe` is the identity additive homomorphism. -/
@[scoped simp] theorem transLe_refl (T : ProjectiveTower.{u}) (r : ℕ) (h : r ≤ r) :
    transLe T r r h = AddMonoidHom.id (T.level r) := by
  rcases r with _ | s
  · rfl
  · unfold transLe
    split_ifs with hle
    · exact absurd hle (Nat.not_succ_le_self s)
    · rfl
/-- Right-step unfolding of `transLe`: transitioning from `s + 1` to `r` factors through `s`. -/
@[scoped simp] theorem transLe_succ_right (T : ProjectiveTower.{u}) (r s : ℕ) (hrs : r ≤ s)
    (hrs1 : r ≤ s + 1) : transLe T r (s + 1) hrs1 = (transLe T r s hrs).comp (T.trans s) := by
  conv_lhs => unfold transLe
  split_ifs
  rfl
/-- Single-step specialization `transLe T r (r + 1) _ = T.trans r`. -/
@[scoped simp] theorem transLe_succ (T : ProjectiveTower.{u}) (r : ℕ) (h : r ≤ r + 1) :
    transLe T r (r + 1) h = T.trans r := by
  rw [transLe_succ_right T r r (Nat.le_refl r) h, transLe_refl, AddMonoidHom.id_comp]
/-- Functoriality of `transLe` under composition across `r ≤ s ≤ t`. -/
theorem transLe_comp (T : ProjectiveTower.{u}) (r s t : ℕ) (hrs : r ≤ s) (hst : s ≤ t)
    (hrt : r ≤ t) : (transLe T r s hrs).comp (transLe T s t hst) = transLe T r t hrt := by
  induction t with
  | zero =>
    obtain rfl : s = 0 := Nat.eq_zero_of_le_zero hst
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs
    rw [transLe_refl, AddMonoidHom.comp_id]
  | succ t ih =>
    by_cases h : s ≤ t
    · rw [transLe_succ_right T s t h hst, transLe_succ_right T r t (Nat.le_trans hrs h) hrt,
        ← AddMonoidHom.comp_assoc, ih h (Nat.le_trans hrs h)]
    · obtain rfl : s = t + 1 := Nat.le_antisymm hst (Nat.gt_of_not_le h)
      rw [transLe_refl, AddMonoidHom.comp_id]
/-- Elementwise composition formula for `transLe` across `r ≤ s ≤ t`. -/
@[scoped simp] theorem transLe_transLe (T : ProjectiveTower.{u}) (r s t : ℕ) (hrs : r ≤ s)
    (hst : s ≤ t) (hrt : r ≤ t) (x : T.level t) :
    transLe T r s hrs (transLe T s t hst x) = transLe T r t hrt x :=
  DFunLike.congr_fun (transLe_comp T r s t hrs hst hrt) x
/-- Left-step unfolding of `transLe` when `r + 1 ≤ s`. -/
theorem transLe_succ_left (T : ProjectiveTower.{u}) (r s : ℕ) (hrs1 : r + 1 ≤ s) (hrs : r ≤ s) :
    transLe T r s hrs = (T.trans r).comp (transLe T (r + 1) s hrs1) := by
  rw [← transLe_succ T r (Nat.le_succ r)]
  exact (transLe_comp T r (r + 1) s (Nat.le_succ r) hrs1 hrs).symm
/-- Jannsen's shift endomorphism `Δ x r = x r - T.trans r (x (r + 1))` on `∀ r, T.level r`. -/
def shiftMap (T : ProjectiveTower.{u}) : (∀ r, T.level r) →+ (∀ r, T.level r) :=
  AddMonoidHom.mk' (fun x r ↦ x r - T.trans r (x (r + 1))) fun x y ↦ funext fun r ↦ by
    simp only [Pi.add_apply, map_add]
    abel
/-- Coordinatewise evaluation of `shiftMap`. -/
@[scoped simp] theorem shiftMap_apply (T : ProjectiveTower.{u}) (x : ∀ r, T.level r) (r : ℕ) :
    shiftMap T x r = x r - T.trans r (x (r + 1)) := rfl
/-- Projective limit `lim_← A_r`, realized as `(shiftMap T).ker` of coherent threads. -/
def projLim (T : ProjectiveTower.{u}) : AddSubgroup (∀ r, T.level r) := (shiftMap T).ker
/-- Membership in `projLim T` holds iff `T.trans r (x (r + 1)) = x r` for all `r : ℕ`. -/
@[scoped simp] theorem mem_projLim_iff (T : ProjectiveTower.{u}) (x : ∀ r, T.level r) :
    x ∈ projLim T ↔ ∀ r, T.trans r (x (r + 1)) = x r := by
  rw [projLim, AddMonoidHom.mem_ker, funext_iff]
  exact forall_congr' fun r ↦ by rw [shiftMap_apply, Pi.zero_apply, sub_eq_zero, eq_comm]
/-- Coherent threads in `projLim T` are invariant under all multi-step transitions `transLe`. -/
theorem projLim_transLe (T : ProjectiveTower.{u}) {x : ∀ r, T.level r} (hx : x ∈ projLim T)
    (r s : ℕ) (hrs : r ≤ s) : transLe T r s hrs (x s) = x r := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs
    rw [transLe_refl, AddMonoidHom.id_apply]
  | succ s ih =>
    by_cases h : r ≤ s
    · rw [transLe_succ_right T r s h hrs, AddMonoidHom.comp_apply,
        (mem_projLim_iff T x).mp hx s, ih h]
    · obtain rfl : r = s + 1 := Nat.le_antisymm hrs (Nat.gt_of_not_le h)
      rw [transLe_refl, AddMonoidHom.id_apply]
/-- Jannsen's first derived inverse limit `R¹ lim_← A_r = (∏_r A_r) ⧸ range(shiftMap T)`. -/
def R1ProjLim (T : ProjectiveTower.{u}) : Type u := (∀ r, T.level r) ⧸ (shiftMap T).range
/-- Scoped additive commutative group instance on `R1ProjLim T`. -/
scoped instance instR1Grp (T : ProjectiveTower.{u}) : AddCommGroup (R1ProjLim T) :=
  QuotientAddGroup.Quotient.addCommGroup (shiftMap T).range
/-- Canonical quotient homomorphism `(∀ r, T.level r) →+ R1ProjLim T`. -/
def r1Mk (T : ProjectiveTower.{u}) : (∀ r, T.level r) →+ R1ProjLim T :=
  QuotientAddGroup.mk' (shiftMap T).range
/-- Surjectivity of the quotient projection `r1Mk T`. -/
theorem surjective_r1Mk (T : ProjectiveTower.{u}) : Function.Surjective (r1Mk T) :=
  QuotientAddGroup.mk'_surjective (shiftMap T).range
/-- Kernel characterization of `r1Mk T`: `r1Mk T x = 0` iff `x ∈ (shiftMap T).range`. -/
@[scoped simp] theorem r1Mk_eq_zero_iff (T : ProjectiveTower.{u}) (x : ∀ r, T.level r) :
    r1Mk T x = 0 ↔ x ∈ (shiftMap T).range := QuotientAddGroup.eq_zero_iff x
/-- Every coboundary `shiftMap T x` vanishes in `R1ProjLim T`. -/
@[scoped simp] theorem r1Mk_shiftMap (T : ProjectiveTower.{u}) (x : ∀ r, T.level r) :
    r1Mk T (shiftMap T x) = 0 := (r1Mk_eq_zero_iff T (shiftMap T x)).mpr ⟨x, rfl⟩
/-- `R1ProjLim T` is a subsingleton if and only if `shiftMap T` is surjective. -/
theorem subsingleton_r1ProjLim_iff (T : ProjectiveTower.{u}) :
    Subsingleton (R1ProjLim T) ↔ Function.Surjective (shiftMap T) := by
  refine ⟨fun hsub y ↦ (r1Mk_eq_zero_iff T y).mp (hsub.elim (r1Mk T y) 0),
    fun hsurj ↦ ⟨fun u v ↦ ?_⟩⟩
  obtain ⟨x, rfl⟩ := surjective_r1Mk T u
  obtain ⟨y, rfl⟩ := surjective_r1Mk T v
  have hxy : r1Mk T (x - y) = 0 := (r1Mk_eq_zero_iff T (x - y)).mpr (hsurj (x - y))
  rwa [map_sub, sub_eq_zero] at hxy
/-- Levelwise family of additive homomorphisms between projective towers, paired with `step`. -/
structure TowerHom (A B : ProjectiveTower.{u}) : Type u where
  /-- The additive group homomorphism `A_r →+ B_r` at level `r : ℕ`. -/
  app : ∀ r, A.level r →+ B.level r
  /-- Shifted evaluation `A_{r+1} →+ B_r` (`B.trans r ∘ app (r + 1)` on coherent maps). -/
  step : ∀ r, A.level (r + 1) →+ B.level r
/-- Construct a canonical `TowerHom` from a levelwise family `f : ∀ r, A.level r →+ B.level r`. -/
def mkTowerHom {A B : ProjectiveTower.{u}} (f : ∀ r, A.level r →+ B.level r) : TowerHom A B :=
  { app := f, step := fun r ↦ (B.trans r).comp (f (r + 1)) }
/-- Compatibility predicate for `f : TowerHom A B` commuting with transitions. -/
def IsTowerHom {A B : ProjectiveTower.{u}} (f : TowerHom A B) : Prop :=
  (∀ r x, f.app r (A.trans r x) = B.trans r (f.app (r + 1) x)) ∧
    ∀ r, f.step r = (B.trans r).comp (f.app (r + 1))
/-- Identity `TowerHom` on a projective tower `T`. -/
def idTowerHom (T : ProjectiveTower.{u}) : TowerHom T T := mkTowerHom fun _ ↦ AddMonoidHom.id _
/-- Composition of `TowerHom` morphisms. -/
def compTowerHom {A B C : ProjectiveTower.{u}} (g : TowerHom B C) (f : TowerHom A B) :
    TowerHom A C := mkTowerHom fun r ↦ (g.app r).comp (f.app r)
/-- The identity morphism `idTowerHom T` satisfies `IsTowerHom`. -/
theorem isTowerHom_id (T : ProjectiveTower.{u}) : IsTowerHom (idTowerHom T) :=
  ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
/-- `IsTowerHom` is closed under `compTowerHom`. -/
theorem isTowerHom_comp {A B C : ProjectiveTower.{u}} {g : TowerHom B C} {f : TowerHom A B}
    (hg : IsTowerHom g) (hf : IsTowerHom f) : IsTowerHom (compTowerHom g f) := by
  refine ⟨fun r x ↦ ?_, fun _ ↦ rfl⟩
  simp only [compTowerHom, mkTowerHom, AddMonoidHom.comp_apply]
  rw [hf.1 r x, hg.1 r (f.app (r + 1) x)]
/-- Commutation of `shiftMap` with a compatible `TowerHom`. -/
theorem shiftMap_towerHom {A B : ProjectiveTower.{u}} {f : TowerHom A B} (hf : IsTowerHom f)
    (x : ∀ r, A.level r) (r : ℕ) :
    shiftMap B (fun s ↦ f.app s (x s)) r = f.app r (shiftMap A x r) := by
  simp only [shiftMap_apply, map_sub, hf.1 r (x (r + 1))]
/-- Induced homomorphism `projLim A →+ projLim B` along a compatible `TowerHom`. -/
def projLimMap {A B : ProjectiveTower.{u}} (f : TowerHom A B) (hf : IsTowerHom f) :
    projLim A →+ projLim B :=
  AddMonoidHom.mk' (fun x ↦ ⟨fun r ↦ f.app r (x.1 r), (mem_projLim_iff B _).mpr fun r ↦ by
    rw [← hf.1 r (x.1 (r + 1)), (mem_projLim_iff A x.1).mp x.2 r]⟩)
    fun x y ↦ Subtype.ext <| funext fun r ↦ map_add (f.app r) (x.1 r) (y.1 r)
/-- Coordinatewise evaluation of `projLimMap`. -/
@[scoped simp] theorem projLimMap_coe {A B : ProjectiveTower.{u}} (f : TowerHom A B)
    (hf : IsTowerHom f) (x : projLim A) (r : ℕ) : (projLimMap f hf x).1 r = f.app r (x.1 r) := rfl
/-- Functorial identity law for `projLimMap`. -/
@[scoped simp] theorem projLimMap_id (T : ProjectiveTower.{u}) :
    projLimMap (idTowerHom T) (isTowerHom_id T) = AddMonoidHom.id (projLim T) :=
  AddMonoidHom.ext fun _ ↦ Subtype.ext rfl
/-- Functorial composition law for `projLimMap`. -/
theorem projLimMap_comp {A B C : ProjectiveTower.{u}} {g : TowerHom B C} {f : TowerHom A B}
    (hg : IsTowerHom g) (hf : IsTowerHom f) :
    projLimMap (compTowerHom g f) (isTowerHom_comp hg hf) =
      (projLimMap g hg).comp (projLimMap f hf) := AddMonoidHom.ext fun _ ↦ Subtype.ext rfl
/-- Induced homomorphism `R1ProjLim A →+ R1ProjLim B` along a compatible `TowerHom`. -/
def r1Map {A B : ProjectiveTower.{u}} (f : TowerHom A B) (hf : IsTowerHom f) :
    R1ProjLim A →+ R1ProjLim B :=
  QuotientAddGroup.lift (shiftMap A).range
    ((r1Mk B).comp (AddMonoidHom.mk' (fun x r ↦ f.app r (x r))
      fun x y ↦ funext fun r ↦ map_add (f.app r) (x r) (y r)))
    (by
      rintro _ ⟨x, rfl⟩
      have heq : (fun r ↦ f.app r (shiftMap A x r)) = shiftMap B (fun s ↦ f.app s (x s)) :=
        funext fun r ↦ (shiftMap_towerHom hf x r).symm
      change r1Mk B (fun r ↦ f.app r (shiftMap A x r)) = 0
      rw [heq, r1Mk_shiftMap])
/-- Action of `r1Map` on quotient classes `r1Mk A x`. -/
@[scoped simp] theorem r1Map_mk {A B : ProjectiveTower.{u}} (f : TowerHom A B) (hf : IsTowerHom f)
    (x : ∀ r, A.level r) : r1Map f hf (r1Mk A x) = r1Mk B (fun r ↦ f.app r (x r)) := rfl
/-- Functorial identity law for `r1Map`. -/
@[scoped simp] theorem r1Map_id (T : ProjectiveTower.{u}) :
    r1Map (idTowerHom T) (isTowerHom_id T) = AddMonoidHom.id (R1ProjLim T) :=
  AddMonoidHom.ext fun u ↦ Quotient.inductionOn' u fun _ ↦ rfl
/-- Functorial composition law for `r1Map`. -/
theorem r1Map_comp {A B C : ProjectiveTower.{u}} {g : TowerHom B C} {f : TowerHom A B}
    (hg : IsTowerHom g) (hf : IsTowerHom f) :
    r1Map (compTowerHom g f) (isTowerHom_comp hg hf) = (r1Map g hg).comp (r1Map f hf) :=
  AddMonoidHom.ext fun u ↦ Quotient.inductionOn' u fun _ ↦ rfl
end ProjectiveTowers
/-! ### 2. The Six-Term Derived-Limit Exact Sequence -/
section SixTermSequence
/-- Levelwise short exactness predicate `0 → A →^i B →^p C → 0` for projective towers. -/
def IsExactTower {A B C : ProjectiveTower.{u}} (i : TowerHom A B) (p : TowerHom B C) : Prop :=
  (∀ r, Function.Injective (i.app r)) ∧ (∀ r, Function.Surjective (p.app r)) ∧
    ∀ r, (p.app r).ker = (i.app r).range
private theorem exact_app_zero {A B C : ProjectiveTower.{u}} {i : TowerHom A B}
    {p : TowerHom B C} (hse : IsExactTower i p) (r : ℕ) (x : A.level r) :
    p.app r (i.app r x) = 0 := AddMonoidHom.mem_ker.mp (hse.2.2 r ▸ ⟨x, rfl⟩)
/-- For `c ∈ projLim C` and a levelwise lift `b`, `shiftMap B b r` lies in `(i.app r).range`. -/
theorem shift_lift_mem_range {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hp : IsTowerHom p) (hse : IsExactTower i p) (c : projLim C) {b : ∀ r, B.level r}
    (hb : ∀ r, p.app r (b r) = c.1 r) (r : ℕ) : shiftMap B b r ∈ (i.app r).range := by
  rw [← hse.2.2 r, AddMonoidHom.mem_ker, shiftMap_apply, map_sub, hb r,
    hp.1 r (b (r + 1)), hb (r + 1), (mem_projLim_iff C c.1).mp c.2 r, sub_self]
/-- Independence of the pullback class in `R1ProjLim A` from the choice of levelwise lift `b`. -/
theorem connectingClass_indep {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hi : IsTowerHom i) (hse : IsExactTower i p) (c : projLim C) {b b' : ∀ r, B.level r}
    (hb : ∀ r, p.app r (b r) = c.1 r) (hb' : ∀ r, p.app r (b' r) = c.1 r) {a a' : ∀ r, A.level r}
    (ha : ∀ r, i.app r (a r) = shiftMap B b r) (ha' : ∀ r, i.app r (a' r) = shiftMap B b' r) :
    r1Mk A a = r1Mk A a' := by
  have hdiff : ∀ r, b r - b' r ∈ (i.app r).range := fun r ↦ by
    rw [← hse.2.2 r, AddMonoidHom.mem_ker, map_sub, hb r, hb' r, sub_self]
  let u : ∀ r, A.level r := fun r ↦ Classical.choose (hdiff r)
  have hu : ∀ r, i.app r (u r) = b r - b' r := fun r ↦ Classical.choose_spec (hdiff r)
  have hshift : a - a' = shiftMap A u := funext fun r ↦ hse.1 r (by
    simp only [Pi.sub_apply, shiftMap_apply, map_sub, ha, ha', hu, hi.1]
    abel)
  have hzero : r1Mk A (a - a') = 0 := hshift ▸ r1Mk_shiftMap A u
  rwa [map_sub, sub_eq_zero] at hzero
/-- Jannsen's connecting homomorphism `δ : projLim C →+ R1ProjLim A` for `IsExactTower i p`. -/
noncomputable def connectingHom {A B C : ProjectiveTower.{u}} {i : TowerHom A B}
    {p : TowerHom B C} (hi : IsTowerHom i) (hp : IsTowerHom p) (hse : IsExactTower i p) :
    projLim C →+ R1ProjLim A :=
  AddMonoidHom.mk'
    (fun c ↦ r1Mk A fun r ↦ Classical.choose (shift_lift_mem_range hp hse c
      (fun s ↦ Classical.choose_spec (hse.2.1 s (c.1 s))) r))
    fun c₁ c₂ ↦ by
      let liftB (x : projLim C) (s : ℕ) : B.level s := Classical.choose (hse.2.1 s (x.1 s))
      have specB (x : projLim C) (s : ℕ) : p.app s (liftB x s) = x.1 s :=
        Classical.choose_spec (hse.2.1 s (x.1 s))
      let pullA (x : projLim C) (r : ℕ) : A.level r :=
        Classical.choose (shift_lift_mem_range hp hse x (specB x) r)
      have specA (x : projLim C) (r : ℕ) : i.app r (pullA x r) = shiftMap B (liftB x) r :=
        Classical.choose_spec (shift_lift_mem_range hp hse x (specB x) r)
      refine (connectingClass_indep hi hse (c₁ + c₂) (specB (c₁ + c₂))
        (fun r ↦ (map_add (p.app r) (liftB c₁ r) (liftB c₂ r)).trans
          (congrArg₂ _ (specB c₁ r) (specB c₂ r)))
        (specA (c₁ + c₂)) fun r ↦ ?_).trans (map_add (r1Mk A) (pullA c₁) (pullA c₂))
      change i.app r (pullA c₁ r + pullA c₂ r) = shiftMap B (liftB c₁ + liftB c₂) r
      rw [map_add, specA c₁ r, specA c₂ r, map_add]
      rfl
/-- Witness-independent characterization of `connectingHom` via any lift `b` and pullback `a`. -/
theorem connectingHom_spec {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hi : IsTowerHom i) (hp : IsTowerHom p) (hse : IsExactTower i p) (c : projLim C)
    {b : ∀ r, B.level r} (hb : ∀ r, p.app r (b r) = c.1 r) {a : ∀ r, A.level r}
    (ha : ∀ r, i.app r (a r) = shiftMap B b r) : connectingHom hi hp hse c = r1Mk A a :=
  connectingClass_indep hi hse c (fun s ↦ Classical.choose_spec (hse.2.1 s (c.1 s))) hb
    (fun r ↦ Classical.choose_spec (shift_lift_mem_range hp hse c
      (fun s ↦ Classical.choose_spec (hse.2.1 s (c.1 s))) r)) ha
/-- Left exactness at `projLim A`: `projLimMap i` is injective. -/
theorem injective_projLimMap_left {A B C : ProjectiveTower.{u}} {i : TowerHom A B}
    {p : TowerHom B C} (hi : IsTowerHom i) (hse : IsExactTower i p) :
    Function.Injective (projLimMap i hi) :=
  fun _ _ hxy ↦ Subtype.ext <| funext fun r ↦ hse.1 r (congrArg (fun z : projLim B ↦ z.1 r) hxy)
/-- Exactness at `projLim B`: `(projLimMap p).ker = (projLimMap i).range`. -/
theorem exact_projLim_mid {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hi : IsTowerHom i) (hp : IsTowerHom p) (hse : IsExactTower i p) :
    (projLimMap p hp).ker = (projLimMap i hi).range := by
  ext b
  refine ⟨fun hb ↦ ?_, fun ⟨a, ha⟩ ↦ ha ▸ Subtype.ext (funext fun r ↦ exact_app_zero hse r (a.1 r))⟩
  have hmem : ∀ r, b.1 r ∈ (i.app r).range := fun r ↦ by
    rw [← hse.2.2 r, AddMonoidHom.mem_ker]
    exact congrArg (fun z : projLim C ↦ z.1 r) hb
  let a : ∀ r, A.level r := fun r ↦ Classical.choose (hmem r)
  have ha : ∀ r, i.app r (a r) = b.1 r := fun r ↦ Classical.choose_spec (hmem r)
  refine ⟨⟨a, (mem_projLim_iff A a).mpr fun r ↦ hse.1 r ?_⟩, Subtype.ext (funext ha)⟩
  rw [hi.1 r (a (r + 1)), ha (r + 1), ha r, (mem_projLim_iff B b.1).mp b.2 r]
/-- Exactness at `projLim C`: `(connectingHom hi hp hse).ker = (projLimMap p).range`. -/
theorem exact_projLim_right {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hi : IsTowerHom i) (hp : IsTowerHom p) (hse : IsExactTower i p) :
    (connectingHom hi hp hse).ker = (projLimMap p hp).range := by
  ext c
  refine ⟨fun hc ↦ ?_, ?_⟩
  · let b : ∀ r, B.level r := fun r ↦ Classical.choose (hse.2.1 r (c.1 r))
    have hb : ∀ r, p.app r (b r) = c.1 r := fun r ↦ Classical.choose_spec (hse.2.1 r (c.1 r))
    have hmem := shift_lift_mem_range hp hse c hb
    let a : ∀ r, A.level r := fun r ↦ Classical.choose (hmem r)
    have ha : ∀ r, i.app r (a r) = shiftMap B b r := fun r ↦ Classical.choose_spec (hmem r)
    obtain ⟨u, hu⟩ :=
      (r1Mk_eq_zero_iff A a).mp ((connectingHom_spec hi hp hse c hb ha).symm.trans hc)
    let b' : ∀ r, B.level r := fun r ↦ b r - i.app r (u r)
    have hb'_coh : b' ∈ projLim B := (mem_projLim_iff B b').mpr fun r ↦ by
      have h1 : shiftMap B b' r = 0 := by
        change (b r - i.app r (u r)) - B.trans r (b (r + 1) - i.app (r + 1) (u (r + 1))) = 0
        rw [map_sub, ← hi.1 r (u (r + 1))]
        have h2 : (b r - i.app r (u r)) -
              (B.trans r (b (r + 1)) - i.app r (A.trans r (u (r + 1)))) =
            shiftMap B b r - i.app r (shiftMap A u r) := by
          simp only [shiftMap_apply, map_sub]
          abel
        rw [h2, hu, ha r, sub_self]
      exact (sub_eq_zero.mp h1).symm
    refine ⟨⟨b', hb'_coh⟩, Subtype.ext <| funext fun r ↦ ?_⟩
    change p.app r (b r - i.app r (u r)) = c.1 r
    rw [map_sub, hb r, exact_app_zero hse r (u r), sub_zero]
  · rintro ⟨b, rfl⟩
    refine (connectingHom_spec hi hp hse (projLimMap p hp b) (b := b.1) (fun _ ↦ rfl)
      (a := 0) fun r ↦ ?_).trans (map_zero (r1Mk A))
    rw [Pi.zero_apply, map_zero, shiftMap_apply, (mem_projLim_iff B b.1).mp b.2 r, sub_self]
/-- Exactness at `R1ProjLim A`: `(r1Map i).ker = (connectingHom hi hp hse).range`. -/
theorem exact_r1ProjLim_left {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hi : IsTowerHom i) (hp : IsTowerHom p) (hse : IsExactTower i p) :
    (r1Map i hi).ker = (connectingHom hi hp hse).range := by
  ext x
  refine ⟨fun hx ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := surjective_r1Mk A x
    obtain ⟨b, hb⟩ := (r1Mk_eq_zero_iff B _).mp hx
    have hc : (fun r ↦ p.app r (b r)) ∈ projLim C := (mem_projLim_iff C _).mpr fun r ↦
      (sub_eq_zero.mp (by
        have hbr : b r - B.trans r (b (r + 1)) = i.app r (a r) := congrFun hb r
        change p.app r (b r) - C.trans r (p.app (r + 1) (b (r + 1))) = 0
        rw [← hp.1 r (b (r + 1)), ← map_sub, hbr, exact_app_zero hse r (a r)])).symm
    exact ⟨⟨_, hc⟩, connectingHom_spec hi hp hse ⟨_, hc⟩ (fun _ ↦ rfl) fun r ↦ (congrFun hb r).symm⟩
  · subst hc
    have hb : ∀ r, p.app r (Classical.choose (hse.2.1 r (c.1 r))) = c.1 r :=
      fun r ↦ Classical.choose_spec (hse.2.1 r (c.1 r))
    have ha := fun r ↦ Classical.choose_spec (shift_lift_mem_range hp hse c hb r)
    rw [AddMonoidHom.mem_ker, connectingHom_spec hi hp hse c hb ha, r1Map_mk, funext ha,
      r1Mk_shiftMap]
/-- Exactness at `R1ProjLim B`: `(r1Map p).ker = (r1Map i).range`. -/
theorem exact_r1ProjLim_mid {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hi : IsTowerHom i) (hp : IsTowerHom p) (hse : IsExactTower i p) :
    (r1Map p hp).ker = (r1Map i hi).range := by
  ext y
  refine ⟨fun hy ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := surjective_r1Mk B y
    obtain ⟨z, hz⟩ := (r1Mk_eq_zero_iff C _).mp hy
    let w : ∀ r, B.level r := fun r ↦ Classical.choose (hse.2.1 r (z r))
    have hw : ∀ r, p.app r (w r) = z r := fun r ↦ Classical.choose_spec (hse.2.1 r (z r))
    have hb'_mem : ∀ r, (b - shiftMap B w) r ∈ (i.app r).range := fun r ↦ by
      rw [← hse.2.2 r, AddMonoidHom.mem_ker]
      have hzr : z r - C.trans r (z (r + 1)) = p.app r (b r) := congrFun hz r
      change p.app r (b r - (w r - B.trans r (w (r + 1)))) = 0
      rw [map_sub, map_sub, hw r, hp.1 r (w (r + 1)), hw (r + 1), hzr, sub_self]
    refine ⟨r1Mk A fun r ↦ Classical.choose (hb'_mem r), ?_⟩
    rw [r1Map_mk, funext fun r ↦ Classical.choose_spec (hb'_mem r), map_sub, r1Mk_shiftMap,
      sub_zero]
  · subst hx
    obtain ⟨a, rfl⟩ := surjective_r1Mk A x
    have hzero : (fun r ↦ p.app r (i.app r (a r))) = 0 := funext fun r ↦ exact_app_zero hse r (a r)
    rw [AddMonoidHom.mem_ker, r1Map_mk, r1Map_mk, hzero, map_zero]
/-- Right exactness at `R1ProjLim C`: `r1Map p` is surjective. -/
theorem surjective_r1Map_right {A B C : ProjectiveTower.{u}} {i : TowerHom A B} {p : TowerHom B C}
    (hp : IsTowerHom p) (hse : IsExactTower i p) : Function.Surjective (r1Map p hp) := fun w ↦ by
  obtain ⟨c, rfl⟩ := surjective_r1Mk C w
  exact ⟨r1Mk B fun r ↦ Classical.choose (hse.2.1 r (c r)),
    by rw [r1Map_mk, funext fun r ↦ Classical.choose_spec (hse.2.1 r (c r))]⟩

end SixTermSequence

/-! ### 3. Mittag-Leffler Stabilization and Finite-Level Vanishing of `R¹ lim` -/

section MittagLefflerVanishing

/-- A projective tower is levelwise surjective if every single-step transition map is surjective. -/
def IsSurjTower (T : ProjectiveTower.{u}) : Prop := ∀ r, Function.Surjective (T.trans r)
/-- Mittag-Leffler stabilization of the descending image chain `(transLe T r t _).range`. -/
def IsMittagLeffler (T : ProjectiveTower.{u}) : Prop :=
  ∀ r, ∃ (s : ℕ) (hrs : r ≤ s), ∀ t (hrt : r ≤ t), s ≤ t →
    (transLe T r t hrt).range = (transLe T r s hrs).range
/-- Uniform-step strict Mittag-Leffler stabilization with fixed window `d : ℕ`. -/
def IsStrictStab (T : ProjectiveTower.{u}) : Prop :=
  ∃ d : ℕ, ∀ r t (hrt : r ≤ t), r + d ≤ t →
    (transLe T r t hrt).range = (transLe T r (r + d) (Nat.le_add_right r d)).range
/-- Local nilpotence: from every level `r` some multi-step transition `transLe T r s _` vanishes. -/
def IsNilpotentTower (T : ProjectiveTower.{u}) : Prop :=
  ∀ r, ∃ (s : ℕ) (hrs : r ≤ s), transLe T r s hrs = 0
/-- Uniform-step image stabilization implies `IsMittagLeffler`. -/
theorem isMittagLeffler_of_strict {T : ProjectiveTower.{u}} (hstr : IsStrictStab T) :
    IsMittagLeffler T := by
  obtain ⟨d, hd⟩ := hstr
  exact fun r ↦ ⟨r + d, Nat.le_add_right r d, hd r⟩
/-- Surjectivity of `shiftMap T` for any levelwise surjective projective tower `T`. -/
theorem surjective_shift_of_surj {T : ProjectiveTower.{u}} (hsurj : IsSurjTower T) :
    Function.Surjective (shiftMap T) := fun y ↦ by
  let x : ∀ r, T.level r := fun r ↦
    Nat.rec (motive := fun k ↦ T.level k) 0 (fun k xk ↦ Classical.choose (hsurj k (xk - y k))) r
  exact ⟨x, funext fun r ↦ by
    rw [shiftMap_apply, Classical.choose_spec (hsurj r (x r - y r)), sub_sub_cancel]⟩
private def teleSum (Q : ProjectiveTower.{u}) (y : ∀ r, Q.level r) : ∀ (r : ℕ), ℕ → Q.level r
  | _, 0 => 0
  | r, N + 1 => y r + Q.trans r (teleSum Q y (r + 1) N)
private theorem teleSum_succ_sub (Q : ProjectiveTower.{u}) (y : ∀ r, Q.level r) :
    ∀ (N r m : ℕ) (_ : r + N = m) (hrs : r ≤ m),
      teleSum Q y r (N + 1) - teleSum Q y r N = transLe Q r m hrs (y m)
  | 0, r, m, hm, hrs => by
    obtain rfl : r = m := by omega
    change (y r + Q.trans r 0) - 0 = transLe Q r r hrs (y r)
    simp
  | N + 1, r, m, hm, hrs => by
    have hsub : teleSum Q y r (N + 2) - teleSum Q y r (N + 1) =
        Q.trans r (teleSum Q y (r + 1) (N + 1) - teleSum Q y (r + 1) N) := by
      change (y r + Q.trans r (teleSum Q y (r + 1) (N + 1))) -
          (y r + Q.trans r (teleSum Q y (r + 1) N)) = _
      rw [map_sub]
      abel
    have hr1m : r + 1 ≤ m := by omega
    rw [hsub, teleSum_succ_sub Q y N (r + 1) m (by omega) hr1m]
    exact (DFunLike.congr_fun (transLe_succ_left Q r m hr1m hrs) (y m)).symm
private theorem trans_teleSum_eq_of_nil (Q : ProjectiveTower.{u}) (y : ∀ r, Q.level r)
    (r s : ℕ) (hrs : r ≤ s) (hs0 : transLe Q r s hrs = 0) :
    ∀ {N₁ N₂ : ℕ}, s ≤ r + 1 + N₁ → N₁ ≤ N₂ →
      Q.trans r (teleSum Q y (r + 1) N₂) = Q.trans r (teleSum Q y (r + 1) N₁) := by
  intro N₁ N₂ hN₁ hle
  induction N₂ with
  | zero =>
    obtain rfl : N₁ = 0 := Nat.eq_zero_of_le_zero hle
    rfl
  | succ K ih =>
    by_cases hK : N₁ ≤ K
    · rw [← ih hK]
      have hdiff : Q.trans r (teleSum Q y (r + 1) (K + 1)) -
          Q.trans r (teleSum Q y (r + 1) K) = 0 := by
        rw [← map_sub, teleSum_succ_sub Q y K (r + 1) (r + 1 + K) rfl (Nat.le_add_right _ K)]
        have hleft := DFunLike.congr_fun
          (transLe_succ_left Q r (r + 1 + K) (Nat.le_add_right (r + 1) K) (by omega))
          (y (r + 1 + K))
        have hcomp := DFunLike.congr_fun
          (transLe_comp Q r s (r + 1 + K) hrs (by omega) (by omega)) (y (r + 1 + K))
        simp only [AddMonoidHom.comp_apply] at hleft hcomp
        rw [← hleft, ← hcomp, hs0, AddMonoidHom.zero_apply]
      exact sub_eq_zero.mp hdiff
    · obtain rfl : N₁ = K + 1 := Nat.le_antisymm hle (Nat.gt_of_not_le hK)
      rfl
/-- Surjectivity of `shiftMap Q` for any locally nilpotent projective tower `Q`. -/
theorem surjective_shift_of_nilpotent {Q : ProjectiveTower.{u}} (hnil : IsNilpotentTower Q) :
    Function.Surjective (shiftMap Q) := fun y ↦ by
  let s : ℕ → ℕ := fun r ↦ Classical.choose (hnil r)
  have hrs : ∀ r, r ≤ s r := fun r ↦ (Classical.choose_spec (hnil r)).1
  have hs0 : ∀ r, transLe Q r (s r) (hrs r) = 0 := fun r ↦ (Classical.choose_spec (hnil r)).2
  let M : ℕ → ℕ := fun r ↦ Nat.rec (s 0) (fun k mk ↦ max mk (s (k + 1))) r
  have hM_ge : ∀ r, s r ≤ M r := fun r ↦ by
    cases r with
    | zero => exact Nat.le_refl (s 0)
    | succ k => exact Nat.le_max_right (M k) (s (k + 1))
  have hM_mono : ∀ r, M r ≤ M (r + 1) := fun r ↦ Nat.le_max_left (M r) (s (r + 1))
  let x : ∀ r, Q.level r := fun r ↦ teleSum Q y r (M r + 1)
  refine ⟨x, funext fun r ↦ ?_⟩
  have hx_unfold : x r = y r + Q.trans r (teleSum Q y (r + 1) (M r)) := rfl
  have h1 := hM_ge r
  have h2 := hM_mono r
  rw [shiftMap_apply, hx_unfold, @trans_teleSum_eq_of_nil Q y r (s r) (hrs r) (hs0 r)
    (M r) (M (r + 1) + 1) (by omega) (by omega), add_sub_cancel_right]
private noncomputable def mlIndex {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) (r : ℕ) :
    ℕ := Classical.choose (hML r)
private theorem mlIndex_ge {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) (r : ℕ) :
    r ≤ mlIndex hML r := (Classical.choose_spec (hML r)).1
private theorem mlIndex_spec {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) (r t : ℕ)
    (hrt : r ≤ t) (hst : mlIndex hML r ≤ t) :
    (transLe T r t hrt).range = (transLe T r (mlIndex hML r) (mlIndex_ge hML r)).range :=
  (Classical.choose_spec (hML r)).2 t hrt hst
private noncomputable def stabSub {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) (r : ℕ) :
    AddSubgroup (T.level r) := (transLe T r (mlIndex hML r) (mlIndex_ge hML r)).range
private theorem map_stabSub_eq {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) (r : ℕ) :
    ∀ y ∈ stabSub hML r, ∃ z ∈ stabSub hML (r + 1), T.trans r z = y := fun y hy ↦ by
  let M : ℕ := max (mlIndex hML r) (mlIndex hML (r + 1))
  have hr1M : r + 1 ≤ M := Nat.le_trans (mlIndex_ge hML (r + 1)) (Nat.le_max_right _ _)
  have hrM : r ≤ M := Nat.le_trans (Nat.le_succ r) hr1M
  rw [stabSub, ← mlIndex_spec hML r M hrM (Nat.le_max_left _ _)] at hy
  obtain ⟨w, rfl⟩ := hy
  refine ⟨transLe T (r + 1) M hr1M w, ?_,
    (DFunLike.congr_fun (transLe_succ_left T r M hr1M hrM) w).symm⟩
  rw [stabSub, ← mlIndex_spec hML (r + 1) M hr1M (Nat.le_max_right _ _)]
  exact ⟨w, rfl⟩
private theorem trans_mem_stabSub {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) (r : ℕ)
    {z : T.level (r + 1)} (hz : z ∈ stabSub hML (r + 1)) : T.trans r z ∈ stabSub hML r := by
  let M : ℕ := max (mlIndex hML r) (mlIndex hML (r + 1))
  have hr1M : r + 1 ≤ M := Nat.le_trans (mlIndex_ge hML (r + 1)) (Nat.le_max_right _ _)
  have hrM : r ≤ M := Nat.le_trans (Nat.le_succ r) hr1M
  rw [stabSub, ← mlIndex_spec hML (r + 1) M hr1M (Nat.le_max_right _ _)] at hz
  obtain ⟨w, rfl⟩ := hz
  rw [stabSub, ← mlIndex_spec hML r M hrM (Nat.le_max_left _ _)]
  exact ⟨w, DFunLike.congr_fun (transLe_succ_left T r M hr1M hrM) w⟩
private noncomputable def stabTower {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) :
    ProjectiveTower.{u} where
  level r := stabSub hML r
  trans r := AddMonoidHom.mk' (fun z ↦ ⟨T.trans r z.1, trans_mem_stabSub hML r z.2⟩)
    fun x y ↦ Subtype.ext (map_add (T.trans r) x.1 y.1)
private noncomputable def nilQuotTower {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) :
    ProjectiveTower.{u} where
  level r := T.level r ⧸ stabSub hML r
  trans r := QuotientAddGroup.map (stabSub hML (r + 1)) (stabSub hML r) (T.trans r)
    (fun _ hz ↦ trans_mem_stabSub hML r hz)
private theorem transLe_nilQuot_mk {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T)
    (r s : ℕ) (hrs : r ≤ s) (x : T.level s) :
    transLe (nilQuotTower hML) r s hrs (QuotientAddGroup.mk x) =
      QuotientAddGroup.mk (transLe T r s hrs x) := by
  induction s with
  | zero =>
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero hrs
    rw [transLe_refl, transLe_refl]
    rfl
  | succ s ih =>
    by_cases h : r ≤ s
    · rw [transLe_succ_right (nilQuotTower hML) r s h hrs, transLe_succ_right T r s h hrs]
      exact ih h (T.trans s x)
    · obtain rfl : r = s + 1 := Nat.le_antisymm hrs (Nat.gt_of_not_le h)
      rw [transLe_refl, transLe_refl]
      rfl
/-- **Mittag-Leffler Vanishing**: every Mittag-Leffler tower has trivial `R1ProjLim`. -/
theorem subsingleton_r1ProjLim_of_ml {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) :
    Subsingleton (R1ProjLim T) := by
  let i : TowerHom (stabTower hML) T := mkTowerHom fun r ↦ (stabSub hML r).subtype
  let p : TowerHom T (nilQuotTower hML) := mkTowerHom fun r ↦ QuotientAddGroup.mk' (stabSub hML r)
  have hi : IsTowerHom i := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hp : IsTowerHom p := ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩
  have hse : IsExactTower i p := ⟨fun _ ↦ Subtype.val_injective,
    fun r ↦ QuotientAddGroup.mk'_surjective (stabSub hML r),
    fun r ↦ (QuotientAddGroup.ker_mk' _).trans (AddSubgroup.range_subtype _).symm⟩
  have hI_surj : IsSurjTower (stabTower hML) := fun r y ↦
    let ⟨z, hz, htz⟩ := map_stabSub_eq hML r y.1 y.2
    ⟨⟨z, hz⟩, Subtype.ext htz⟩
  have hQ_nil : IsNilpotentTower (nilQuotTower hML) := fun r ↦
    ⟨mlIndex hML r, mlIndex_ge hML r, AddMonoidHom.ext fun u ↦ by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (stabSub hML (mlIndex hML r)) u
      exact (transLe_nilQuot_mk hML r _ _ x).trans ((QuotientAddGroup.eq_zero_iff _).mpr ⟨x, rfl⟩)⟩
  have hI := (subsingleton_r1ProjLim_iff _).mpr (surjective_shift_of_surj hI_surj)
  have hQ := (subsingleton_r1ProjLim_iff _).mpr (surjective_shift_of_nilpotent hQ_nil)
  have hz : ∀ w : R1ProjLim T, w = 0 := fun w ↦ by
    have hker : w ∈ (r1Map p hp).ker := hQ.elim (r1Map p hp w) 0
    rw [exact_r1ProjLim_mid hi hp hse] at hker
    obtain ⟨a, rfl⟩ := hker
    rw [hI.elim a 0, map_zero]
  exact ⟨fun u v ↦ (hz u).trans (hz v).symm⟩
/-- Surjectivity of `shiftMap T` for every Mittag-Leffler projective tower `T`. -/
theorem surjective_shift_of_ml {T : ProjectiveTower.{u}} (hML : IsMittagLeffler T) :
    Function.Surjective (shiftMap T) :=
  (subsingleton_r1ProjLim_iff T).mp (subsingleton_r1ProjLim_of_ml hML)
/-- **Finite-Level Mittag-Leffler**: every levelwise `Finite` tower is Mittag-Leffler. -/
theorem isMittagLeffler_of_finite (T : ProjectiveTower.{u}) [∀ r, Finite (T.level r)] :
    IsMittagLeffler T := by
  classical
  intro r
  let H : ℕ → AddSubgroup (T.level r) :=
    fun k ↦ (transLe T r (r + k) (Nat.le_add_right r k)).range
  have hH_anti : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → H k₂ ≤ H k₁ := fun hle _ ⟨x, hx⟩ ↦
    ⟨transLe T (r + _) (r + _) (Nat.add_le_add_left hle r) x,
      (DFunLike.congr_fun (transLe_comp T r _ _ (Nat.le_add_right r _)
        (Nat.add_le_add_left hle r) (Nat.le_add_right r _)) x).trans hx⟩
  have hex : ∃ n, ∃ k, Nat.card (H k) = n := ⟨Nat.card (H 0), 0, rfl⟩
  obtain ⟨k₀, hk₀⟩ := Nat.find_spec hex
  have hstab : ∀ k, k₀ ≤ k → H k = H k₀ := fun k hk ↦ by
    have hle : H k ≤ H k₀ := hH_anti hk
    by_contra hne
    obtain ⟨y, hy₀, hyk⟩ : ∃ y : T.level r, y ∈ H k₀ ∧ y ∉ H k := by
      by_contra hall
      exact hne (le_antisymm hle fun y hy₀ ↦ by_contra fun hyk ↦ hall ⟨y, hy₀, hyk⟩)
    let fk := Fintype.ofFinite (H k)
    let fk₀ := Fintype.ofFinite (H k₀)
    let ι : H k → H k₀ := fun z ↦ ⟨z.1, hle z.2⟩
    have hlt_ft : @Fintype.card (H k) fk < @Fintype.card (H k₀) fk₀ :=
      @Fintype.card_lt_of_injective_not_surjective (H k) (H k₀) fk fk₀ ι
        (fun _ _ hab ↦ Subtype.ext (congrArg (fun x : H k₀ ↦ x.1) hab)) fun hsurj ↦ by
          obtain ⟨z, hz⟩ := hsurj ⟨y, hy₀⟩
          have hval : z.1 = y := congrArg Subtype.val hz
          exact hyk (hval ▸ z.2)
    have hck : Nat.card (H k) = @Fintype.card (H k) fk := @Nat.card_eq_fintype_card (H k) fk
    have hck0 : Nat.card (H k₀) = @Fintype.card (H k₀) fk₀ := @Nat.card_eq_fintype_card (H k₀) fk₀
    exact Nat.find_min hex (by omega) ⟨k, rfl⟩
  refine ⟨r + k₀, Nat.le_add_right r k₀, fun t hrt hst ↦ ?_⟩
  have hrange : (transLe T r t hrt).range = H (t - r) := by
    have ht_eq : t = r + (t - r) := (Nat.add_sub_of_le hrt).symm
    change (transLe T r t hrt).range = (transLe T r (r + (t - r)) _).range
    congr!
  rw [hrange, hstab (t - r) (by omega)]
/-- **Finite-Level Vanishing**: if every `T.level r` is `Finite`, `R1ProjLim T` vanishes. -/
theorem subsingleton_r1ProjLim_of_finite (T : ProjectiveTower.{u}) [∀ r, Finite (T.level r)] :
    Subsingleton (R1ProjLim T) := subsingleton_r1ProjLim_of_ml (isMittagLeffler_of_finite T)

end MittagLefflerVanishing

/-! ### 4. Homotopy-Limit Continuous Cohomology and S-Integer Mittag-Leffler Collapse -/

section JannsenContinuousEtale

/-- Projective cochain tower `(C^q_r, d^q_r)_{q, r ∈ ℕ}` of additive commutative groups. -/
structure EtaleCochain : Type (u + 1) where
  /-- The projective tower `C^q` of cochains in cohomological degree `q : ℕ`. -/
  deg : ℕ → ProjectiveTower.{u}
  /-- The coboundary morphism `d^q : C^q → C^{q+1}` at degree `q : ℕ`. -/
  diff : ∀ q, TowerHom (deg q) (deg (q + 1))
/-- Cochain-tower axioms: each `K.diff q` is a compatible `TowerHom` and `d^{q+1} ∘ d^q = 0`. -/
def IsCochainTower (K : EtaleCochain.{u}) : Prop :=
  (∀ q, IsTowerHom (K.diff q)) ∧ ∀ q r x, (K.diff (q + 1)).app r ((K.diff q).app r x) = 0
/-- Compatibility predicate for a cochain morphism `f` between `EtaleCochain` towers. -/
def IsCochainHom {K L : EtaleCochain.{u}} (f : ∀ q, TowerHom (K.deg q) (L.deg q)) : Prop :=
  (∀ q, IsTowerHom (f q)) ∧
    ∀ q r x, (f (q + 1)).app r ((K.diff q).app r x) = (L.diff q).app r ((f q).app r x)
/-- Shifted degree tower equal to the trivial `PUnit` tower at `0` and `K.deg m` at `m + 1`. -/
def prevTower (K : EtaleCochain.{u}) : ℕ → ProjectiveTower.{u}
  | 0 => { level := fun _ ↦ PUnit.{u + 1}, trans := fun _ ↦ 0 }
  | m + 1 => K.deg m
/-- Shifted coboundary `prevTower K q → K.deg q` (`0` at `q = 0`, `K.diff m` at `q = m + 1`). -/
def prevDiff (K : EtaleCochain.{u}) : ∀ q, TowerHom (prevTower K q) (K.deg q)
  | 0 => mkTowerHom fun _ ↦ 0
  | m + 1 => K.diff m
/-- For an `IsCochainTower`, `prevDiff K q` is a compatible `TowerHom` in every degree `q`. -/
theorem isTowerHom_prevDiff {K : EtaleCochain.{u}} (hK : IsCochainTower K) :
    ∀ q, IsTowerHom (prevDiff K q)
  | 0 => ⟨fun r _ ↦ (map_zero ((K.deg 0).trans r)).symm, fun _ ↦ rfl⟩
  | m + 1 => hK.1 m
/-- Composite `(K.diff q) ∘ (prevDiff K q)` vanishes in every degree `q`. -/
theorem diff_comp_prevDiff {K : EtaleCochain.{u}} (hK : IsCochainTower K) :
    ∀ q r (y : (prevTower K q).level r), (K.diff q).app r ((prevDiff K q).app r y) = 0
  | 0, r, _ => map_zero ((K.diff 0).app r)
  | m + 1, r, y => hK.2 m r y
/-- Subgroup of degree-`q` cocycles `ker(d^q_r)` at tower level `r`. -/
def cocycleSub (K : EtaleCochain.{u}) (q r : ℕ) : AddSubgroup ((K.deg q).level r) :=
  ((K.diff q).app r).ker
/-- Subgroup of degree-`q` coboundaries `range(prevDiff K q)` at tower level `r`. -/
def coboundSub (K : EtaleCochain.{u}) (q r : ℕ) : AddSubgroup ((K.deg q).level r) :=
  ((prevDiff K q).app r).range
/-- Finite-level cohomology group `H^q_r = Z^q_r / B^q_r` at degree `q` and torsion level `r`. -/
def CohomLevel (K : EtaleCochain.{u}) (q r : ℕ) : Type u :=
  cocycleSub K q r ⧸ (coboundSub K q r).comap (cocycleSub K q r).subtype
/-- Scoped additive commutative group instance on `CohomLevel K q r`. -/
scoped instance instCohomGrp (K : EtaleCochain.{u}) (q r : ℕ) : AddCommGroup (CohomLevel K q r) :=
  QuotientAddGroup.Quotient.addCommGroup ((coboundSub K q r).comap (cocycleSub K q r).subtype)
/-- Canonical quotient map `Z^q_r →+ H^q_r`. -/
def cohomMk (K : EtaleCochain.{u}) (q r : ℕ) : cocycleSub K q r →+ CohomLevel K q r :=
  QuotientAddGroup.mk' ((coboundSub K q r).comap (cocycleSub K q r).subtype)
/-- A cocycle `z` vanishes in `CohomLevel K q r` iff `z.1 ∈ coboundSub K q r`. -/
@[scoped simp] theorem cohomMk_eq_zero_iff (K : EtaleCochain.{u}) (q r : ℕ)
    (z : cocycleSub K q r) : cohomMk K q r z = 0 ↔ z.1 ∈ coboundSub K q r :=
  QuotientAddGroup.eq_zero_iff z
/-- Surjectivity of `cohomMk K q r`. -/
theorem surjective_cohomMk (K : EtaleCochain.{u}) (q r : ℕ) :
    Function.Surjective (cohomMk K q r) :=
  QuotientAddGroup.mk'_surjective ((coboundSub K q r).comap (cocycleSub K q r).subtype)
/-- Projective tower `(H^q_r)_{r ∈ ℕ}` of finite-level cohomology groups at degree `q`. -/
def cohomTower (K : EtaleCochain.{u}) (hK : IsCochainTower K) (q : ℕ) : ProjectiveTower.{u} where
  level r := CohomLevel K q r
  trans r := QuotientAddGroup.map
    ((coboundSub K q (r + 1)).comap (cocycleSub K q (r + 1)).subtype)
    ((coboundSub K q r).comap (cocycleSub K q r).subtype)
    (AddMonoidHom.mk' (fun z ↦ ⟨(K.deg q).trans r z.1, by
      rw [cocycleSub, AddMonoidHom.mem_ker, (hK.1 q).1 r z.1]
      have hz0 : (K.diff q).app (r + 1) z.1 = 0 := z.2
      rw [hz0, map_zero]⟩) fun x y ↦ Subtype.ext (map_add ((K.deg q).trans r) x.1 y.1))
    (fun z ⟨w, hw⟩ ↦ ⟨(prevTower K q).trans r w,
      ((isTowerHom_prevDiff hK q).1 r w).trans (congrArg ((K.deg q).trans r) hw)⟩)
/-- Differential `D^k` of Jannsen's homotopy-limit cone. -/
def coneDiff (K : EtaleCochain.{u}) (k : ℕ) :
    ((∀ r, (K.deg k).level r) × (∀ r, (prevTower K k).level r)) →+
      ((∀ r, (K.deg (k + 1)).level r) × (∀ r, (prevTower K (k + 1)).level r)) :=
  AddMonoidHom.mk'
    (fun p ↦ (fun r ↦ (K.diff k).app r (p.1 r),
      shiftMap (K.deg k) p.1 - fun r ↦ (prevDiff K k).app r (p.2 r)))
    fun p₁ p₂ ↦ Prod.ext (funext fun r ↦ map_add ((K.diff k).app r) (p₁.1 r) (p₂.1 r))
      (funext fun r ↦ by
        change shiftMap (K.deg k) (p₁.1 + p₂.1) r - (prevDiff K k).app r (p₁.2 r + p₂.2 r) =
          (shiftMap (K.deg k) p₁.1 r - (prevDiff K k).app r (p₁.2 r)) +
            (shiftMap (K.deg k) p₂.1 r - (prevDiff K k).app r (p₂.2 r))
        rw [map_add, Pi.add_apply, map_add]
        abel)
/-- `D^{k+1} ∘ D^k = 0` on Jannsen's homotopy-limit cone. -/
theorem coneDiff_comp_zero {K : EtaleCochain.{u}} (hK : IsCochainTower K) (k : ℕ)
    (p : (∀ r, (K.deg k).level r) × (∀ r, (prevTower K k).level r)) :
    coneDiff K (k + 1) (coneDiff K k p) = 0 := by
  refine Prod.ext (funext fun r ↦ hK.2 k r (p.1 r)) (funext fun r ↦ ?_)
  change ((K.diff k).app r (p.1 r) -
        (K.deg (k + 1)).trans r ((K.diff k).app (r + 1) (p.1 (r + 1)))) -
      (K.diff k).app r ((p.1 r - (K.deg k).trans r (p.1 (r + 1))) -
        (prevDiff K k).app r (p.2 r)) = 0
  rw [map_sub, map_sub, (hK.1 k).1 r (p.1 (r + 1)), diff_comp_prevDiff hK k r (p.2 r),
    sub_zero, sub_self]
/-- Subgroup of continuous `k`-cocycles `ker(coneDiff K k)`. -/
def coneCocycle (K : EtaleCochain.{u}) (k : ℕ) :
    AddSubgroup ((∀ r, (K.deg k).level r) × (∀ r, (prevTower K k).level r)) := (coneDiff K k).ker
/-- Subgroup of continuous `k`-coboundaries (`⊥` at `k = 0`, `range(coneDiff K m)` at `m + 1`). -/
def coneCobound (K : EtaleCochain.{u}) :
    ∀ k, AddSubgroup ((∀ r, (K.deg k).level r) × (∀ r, (prevTower K k).level r))
  | 0 => ⊥
  | m + 1 => (coneDiff K m).range
/-- Jannsen's continuous hypercohomology `H^k_cont(K)` realized via the homotopy-limit cone. -/
def ContCohom (K : EtaleCochain.{u}) (k : ℕ) : Type u :=
  coneCocycle K k ⧸ (coneCobound K k).comap (coneCocycle K k).subtype
/-- Scoped additive commutative group instance on `ContCohom K k`. -/
scoped instance instContGrp (K : EtaleCochain.{u}) (k : ℕ) : AddCommGroup (ContCohom K k) :=
  QuotientAddGroup.Quotient.addCommGroup ((coneCobound K k).comap (coneCocycle K k).subtype)
/-- Canonical quotient map `coneCocycle K k →+ ContCohom K k`. -/
def contMk (K : EtaleCochain.{u}) (k : ℕ) : coneCocycle K k →+ ContCohom K k :=
  QuotientAddGroup.mk' ((coneCobound K k).comap (coneCocycle K k).subtype)
/-- Surjectivity of `contMk K k`. -/
theorem surjective_contMk (K : EtaleCochain.{u}) (k : ℕ) : Function.Surjective (contMk K k) :=
  QuotientAddGroup.mk'_surjective ((coneCobound K k).comap (coneCocycle K k).subtype)
/-- Kernel characterization of `contMk K k`. -/
@[scoped simp] theorem contMk_eq_zero_iff (K : EtaleCochain.{u}) (k : ℕ) (z : coneCocycle K k) :
    contMk K k z = 0 ↔ z.1 ∈ coneCobound K k := QuotientAddGroup.eq_zero_iff z
/-- Cone `(m + 1)`-cocycle `(0, z)` attached to a levelwise `m`-cocycle thread `z`. -/
def coneZeroPair (K : EtaleCochain.{u}) (m : ℕ) (z : ∀ r, cocycleSub K m r) :
    coneCocycle K (m + 1) :=
  ⟨((0 : ∀ r, (K.deg (m + 1)).level r), fun r ↦ (z r).1), by
    change coneDiff K (m + 1) (0, fun r ↦ (z r).1) = 0
    refine Prod.ext (funext fun r ↦ map_zero ((K.diff (m + 1)).app r)) (funext fun r ↦ ?_)
    have hz : (K.diff m).app r (z r).1 = 0 := (z r).2
    change shiftMap (K.deg (m + 1)) 0 r - (K.diff m).app r (z r).1 = 0
    rw [map_zero, Pi.zero_apply, hz, sub_self]⟩
/-- Class `contMk K (m + 1) (coneZeroPair K m z)` depends only on cohomology classes of `z`. -/
theorem contMk_zero_pair_indep (K : EtaleCochain.{u}) (m : ℕ) (z z' : ∀ r, cocycleSub K m r)
    (hzz' : ∀ r, cohomMk K m r (z r) = cohomMk K m r (z' r)) :
    contMk K (m + 1) (coneZeroPair K m z) = contMk K (m + 1) (coneZeroPair K m z') := by
  have hmem : ∀ r, (z r).1 - (z' r).1 ∈ coboundSub K m r := fun r ↦
    (cohomMk_eq_zero_iff K m r (z r - z' r)).mp (by rw [map_sub, sub_eq_zero, hzz' r])
  let v : ∀ r, (prevTower K m).level r := fun r ↦ Classical.choose (hmem r)
  rw [← sub_eq_zero, ← map_sub, contMk_eq_zero_iff]
  refine ⟨(0, -v), Prod.ext (funext fun r ↦ (map_zero ((K.diff m).app r)).trans (sub_self 0).symm)
    (funext fun r ↦ ?_)⟩
  change shiftMap (K.deg m) 0 r - (prevDiff K m).app r (-v r) = (z r).1 - (z' r).1
  rw [map_zero, Pi.zero_apply, map_neg, Classical.choose_spec (hmem r)]
  abel
/-- Jannsen's canonical inclusion `ι_k : R¹ lim_← H^{k-1}_r →+ H^k_cont(K)` (`k ≥ 1`). -/
noncomputable def jannsenIn (K : EtaleCochain.{u}) (hK : IsCochainTower K) :
    ∀ k (_ : 1 ≤ k), R1ProjLim (cohomTower K hK (k - 1)) →+ ContCohom K k
  | 0, hk => absurd hk (by decide)
  | m + 1, _ =>
    let liftC (c : ∀ r, CohomLevel K m r) (r : ℕ) : cocycleSub K m r :=
      Classical.choose (surjective_cohomMk K m r (c r))
    QuotientAddGroup.lift (shiftMap (cohomTower K hK m)).range
      (AddMonoidHom.mk' (fun c ↦ contMk K (m + 1) (coneZeroPair K m (liftC c))) fun c₁ c₂ ↦ by
        have hz₁₂ : ∀ r, cohomMk K m r (liftC (c₁ + c₂) r) =
            cohomMk K m r ((liftC c₁ + liftC c₂) r) := fun r ↦ by
          change cohomMk K m r (liftC (c₁ + c₂) r) = cohomMk K m r (liftC c₁ r + liftC c₂ r)
          rw [map_add, Classical.choose_spec (surjective_cohomMk K m r (c₁ r)),
            Classical.choose_spec (surjective_cohomMk K m r (c₂ r))]
          exact Classical.choose_spec (surjective_cohomMk K m r ((c₁ + c₂) r))
        have hsum_eq : coneZeroPair K m (liftC c₁ + liftC c₂) =
            coneZeroPair K m (liftC c₁) + coneZeroPair K m (liftC c₂) :=
          Subtype.ext (Prod.ext (zero_add 0).symm rfl)
        rw [contMk_zero_pair_indep K m (liftC (c₁ + c₂)) (liftC c₁ + liftC c₂) hz₁₂,
          hsum_eq, map_add])
      (by
        rintro _ ⟨w, rfl⟩
        rw [AddMonoidHom.mem_ker]
        let u := liftC w
        have hu : ∀ r, cohomMk K m r (u r) = w r :=
          fun r ↦ Classical.choose_spec (surjective_cohomMk K m r (w r))
        let zsh : ∀ r, cocycleSub K m r := fun r ↦ ⟨shiftMap (K.deg m) (fun s ↦ (u s).1) r, by
          have hur : (K.diff m).app r (u r).1 = 0 := (u r).2
          have hur1 : (K.diff m).app (r + 1) (u (r + 1)).1 = 0 := (u (r + 1)).2
          rw [cocycleSub, AddMonoidHom.mem_ker, shiftMap_apply, map_sub, hur,
            (hK.1 m).1 r (u (r + 1)).1, hur1, map_zero, sub_self]⟩
        let zch := liftC (shiftMap (cohomTower K hK m) w)
        have hzeq : ∀ r, cohomMk K m r (zch r) = cohomMk K m r (zsh r) := fun r ↦ by
          rw [Classical.choose_spec (surjective_cohomMk K m r (shiftMap (cohomTower K hK m) w r)),
            shiftMap_apply, ← hu r, ← hu (r + 1)]
          rfl
        change contMk K (m + 1) (coneZeroPair K m zch) = 0
        rw [contMk_zero_pair_indep K m zch zsh hzeq, contMk_eq_zero_iff]
        refine ⟨(fun s ↦ (u s).1, 0), Prod.ext (funext fun r ↦ (u r).2) (funext fun r ↦ ?_)⟩
        change shiftMap (K.deg m) (fun s ↦ (u s).1) r - (prevDiff K m).app r 0 = _
        rw [map_zero, sub_zero]
        rfl)
/-- First component of any cone `k`-cocycle lies in `cocycleSub K k r` at every level `r`. -/
theorem coneCocycle_fst_mem (K : EtaleCochain.{u}) (k : ℕ) (p : coneCocycle K k) (r : ℕ) :
    p.1.1 r ∈ cocycleSub K k r :=
  congrFun (congrArg Prod.fst (p.2 : coneDiff K k p.1 = 0)) r
/-- Jannsen's canonical edge homomorphism `ε_k : H^k_cont(K) →+ lim_← H^k_r` in all degrees `k`. -/
def jannsenEdge (K : EtaleCochain.{u}) (hK : IsCochainTower K) (k : ℕ) :
    ContCohom K k →+ projLim (cohomTower K hK k) :=
  QuotientAddGroup.lift ((coneCobound K k).comap (coneCocycle K k).subtype)
    (AddMonoidHom.mk'
      (fun p ↦
        let th : ∀ r, (cohomTower K hK k).level r :=
          fun r ↦ cohomMk K k r ⟨p.1.1 r, coneCocycle_fst_mem K k p r⟩
        ⟨th, (mem_projLim_iff _ th).mpr fun r ↦ by
          have h2 : shiftMap (K.deg k) p.1.1 r - (prevDiff K k).app r (p.1.2 r) = 0 :=
            congrFun (congrArg Prod.snd (p.2 : coneDiff K k p.1 = 0)) r
          change cohomMk K k r ⟨(K.deg k).trans r (p.1.1 (r + 1)), _⟩ = cohomMk K k r ⟨p.1.1 r, _⟩
          symm
          rw [← sub_eq_zero, ← map_sub, cohomMk_eq_zero_iff]
          exact ⟨p.1.2 r, (sub_eq_zero.mp h2).symm⟩⟩)
      fun p q ↦ Subtype.ext (funext fun r ↦ map_add (cohomMk K k r)
        ⟨p.1.1 r, coneCocycle_fst_mem K k p r⟩ ⟨q.1.1 r, coneCocycle_fst_mem K k q r⟩))
    (fun p hp ↦ Subtype.ext <| funext fun r ↦ (cohomMk_eq_zero_iff K k r _).mpr <| by
      cases k with
      | zero =>
        have hp0 : p.1 = 0 := hp
        change p.1.1 r ∈ coboundSub K 0 r
        rw [congrFun (congrArg Prod.fst hp0) r]
        exact AddSubgroup.zero_mem _
      | succ m =>
        obtain ⟨q, hq⟩ := hp
        exact ⟨q.1 r, congrFun (congrArg Prod.fst hq) r⟩)
/-- Coordinatewise evaluation of `jannsenEdge` on `contMk K k p`. -/
@[scoped simp] theorem jannsenEdge_mk (K : EtaleCochain.{u}) (hK : IsCochainTower K) (k : ℕ)
    (p : coneCocycle K k) (r : ℕ) :
    (jannsenEdge K hK k (contMk K k p)).1 r =
      cohomMk K k r ⟨p.1.1 r, coneCocycle_fst_mem K k p r⟩ := rfl
private theorem jannsenIn_succ_spec (K : EtaleCochain.{u}) (hK : IsCochainTower K) (m : ℕ)
    {hm : 1 ≤ m + 1} (z : ∀ r, cocycleSub K m r) :
    jannsenIn K hK (m + 1) hm (r1Mk (cohomTower K hK m)
        (fun r ↦ cohomMk K m r (z r) : ∀ r, (cohomTower K hK m).level r)) =
      contMk K (m + 1) (coneZeroPair K m z) :=
  contMk_zero_pair_indep K m _ z fun r ↦
    Classical.choose_spec (surjective_cohomMk K m r (cohomMk K m r (z r)))
/-- **Jannsen's Homotopy-Limit Short Exact Sequence**: for every `1 ≤ k`,
`0 → R¹ lim_← H^{k-1}_r → H^k_cont(K) → lim_← H^k_r → 0` is short exact. -/
theorem jannsen_shortExact (K : EtaleCochain.{u}) (hK : IsCochainTower K) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (jannsenIn K hK k hk) ∧ Function.Surjective (jannsenEdge K hK k) ∧
      (jannsenEdge K hK k).ker = (jannsenIn K hK k hk).range := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨?_, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro w hw
    obtain ⟨c, rfl⟩ := surjective_r1Mk (cohomTower K hK m) w
    let z : ∀ r, cocycleSub K m r := fun r ↦ Classical.choose (surjective_cohomMk K m r (c r))
    have hz : (fun r ↦ cohomMk K m r (z r) : ∀ r, (cohomTower K hK m).level r) = c :=
      funext fun r ↦ Classical.choose_spec (surjective_cohomMk K m r (c r))
    rw [← hz, jannsenIn_succ_spec K hK m z, contMk_eq_zero_iff] at hw
    obtain ⟨q, hq⟩ := hw
    rw [r1Mk_eq_zero_iff]
    refine ⟨(fun r ↦ cohomMk K m r ⟨q.1 r, congrFun (congrArg Prod.fst hq) r⟩ :
      ∀ r, (cohomTower K hK m).level r), funext fun r ↦ ?_⟩
    rw [← hz]
    have hq2 : shiftMap (K.deg m) q.1 r - (prevDiff K m).app r (q.2 r) = (z r).1 :=
      congrFun (congrArg Prod.snd hq) r
    change cohomMk K m r ⟨q.1 r, _⟩ - cohomMk K m r ⟨(K.deg m).trans r (q.1 (r + 1)), _⟩ =
      cohomMk K m r (z r)
    rw [← sub_eq_zero, ← map_sub, ← map_sub, cohomMk_eq_zero_iff]
    refine ⟨q.2 r, ?_⟩
    change (prevDiff K m).app r (q.2 r) = shiftMap (K.deg m) q.1 r - (z r).1
    rw [← hq2]
    abel
  · intro c
    let z : ∀ r, cocycleSub K (m + 1) r :=
      fun r ↦ Classical.choose (surjective_cohomMk K (m + 1) r (c.1 r))
    have hz : ∀ r, cohomMk K (m + 1) r (z r) = c.1 r :=
      fun r ↦ Classical.choose_spec (surjective_cohomMk K (m + 1) r (c.1 r))
    have hcob : ∀ r, shiftMap (K.deg (m + 1)) (fun s ↦ (z s).1) r ∈ coboundSub K (m + 1) r :=
      fun r ↦ by
        let ztr : cocycleSub K (m + 1) r := ⟨(K.deg (m + 1)).trans r (z (r + 1)).1, by
          change (K.diff (m + 1)).app r _ = 0
          have hzr1 : (K.diff (m + 1)).app (r + 1) (z (r + 1)).1 = 0 := (z (r + 1)).2
          rw [(hK.1 (m + 1)).1 r (z (r + 1)).1, hzr1, map_zero]⟩
        have hcoh : cohomMk K (m + 1) r ztr = cohomMk K (m + 1) r (z r) := by
          change (cohomTower K hK (m + 1)).trans r (cohomMk K (m + 1) (r + 1) (z (r + 1))) = _
          rw [hz (r + 1), hz r, (mem_projLim_iff _ c.1).mp c.2 r]
        exact (cohomMk_eq_zero_iff K (m + 1) r (z r - ztr)).mp (by rw [map_sub, hcoh, sub_self])
    let y : ∀ r, (K.deg m).level r := fun r ↦ Classical.choose (hcob r)
    have hy : ∀ r, (K.diff m).app r (y r) = shiftMap (K.deg (m + 1)) (fun s ↦ (z s).1) r :=
      fun r ↦ Classical.choose_spec (hcob r)
    have hpcoc : ((fun r ↦ (z r).1), y) ∈ coneCocycle K (m + 1) :=
      Prod.ext (funext fun r ↦ (z r).2) (funext fun r ↦ sub_eq_zero.mpr (hy r).symm)
    exact ⟨contMk K (m + 1) ⟨((fun r ↦ (z r).1), y), hpcoc⟩,
      Subtype.ext (funext fun r ↦ (jannsenEdge_mk K hK (m + 1) _ r).trans (hz r))⟩
  · ext w
    refine ⟨fun hw ↦ ?_, ?_⟩
    · obtain ⟨p, rfl⟩ := surjective_contMk K (m + 1) w
      have hp0 : coneDiff K (m + 1) p.1 = 0 := p.2
      have hcob : ∀ r, p.1.1 r ∈ ((K.diff m).app r).range := fun r ↦ by
        have hr1 := congrArg (fun x : projLim (cohomTower K hK (m + 1)) ↦ x.1 r) hw
        exact (cohomMk_eq_zero_iff K (m + 1) r _).mp
          ((jannsenEdge_mk K hK (m + 1) p r).symm.trans hr1)
      let u : ∀ r, (K.deg m).level r := fun r ↦ Classical.choose (hcob r)
      have hu : ∀ r, (K.diff m).app r (u r) = p.1.1 r := fun r ↦ Classical.choose_spec (hcob r)
      let p2 : ∀ r, (K.deg m).level r := p.1.2
      have hzcoc : ∀ r, (p2 - shiftMap (K.deg m) u) r ∈ cocycleSub K m r := fun r ↦ by
        rw [cocycleSub, AddMonoidHom.mem_ker]
        have hp2 : shiftMap (K.deg (m + 1)) p.1.1 r - (K.diff m).app r (p2 r) = 0 :=
          congrFun (congrArg Prod.snd hp0) r
        change (K.diff m).app r (p2 r - (u r - (K.deg m).trans r (u (r + 1)))) = 0
        rw [map_sub, map_sub, hu r, (hK.1 m).1 r (u (r + 1)), hu (r + 1),
          (sub_eq_zero.mp hp2).symm, shiftMap_apply, sub_self]
      let z : ∀ r, cocycleSub K m r := fun r ↦ ⟨(p2 - shiftMap (K.deg m) u) r, hzcoc r⟩
      refine ⟨r1Mk (cohomTower K hK m)
        (fun r ↦ cohomMk K m r (z r) : ∀ r, (cohomTower K hK m).level r), ?_⟩
      rw [jannsenIn_succ_spec K hK m z]
      symm
      rw [← sub_eq_zero, ← map_sub, contMk_eq_zero_iff]
      refine ⟨(u, 0), Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)⟩
      · change (K.diff m).app r (u r) = p.1.1 r - 0
        rw [sub_zero, hu r]
      · change shiftMap (K.deg m) u r - (prevDiff K m).app r 0 =
          p2 r - (p2 r - shiftMap (K.deg m) u r)
        rw [map_zero, sub_zero]
        abel
    · rintro ⟨x, rfl⟩
      obtain ⟨c, rfl⟩ := surjective_r1Mk (cohomTower K hK m) x
      let z : ∀ r, cocycleSub K m r := fun r ↦ Classical.choose (surjective_cohomMk K m r (c r))
      have hz : (fun r ↦ cohomMk K m r (z r) : ∀ r, (cohomTower K hK m).level r) = c :=
        funext fun r ↦ Classical.choose_spec (surjective_cohomMk K m r (c r))
      rw [AddMonoidHom.mem_ker, ← hz, jannsenIn_succ_spec K hK m z]
      exact Subtype.ext (funext fun r ↦ map_zero (cohomMk K (m + 1) r))
/-- Shifted cochain morphism `prevTower K q → prevTower L q`. -/
def prevHom {K L : EtaleCochain.{u}} (f : ∀ q, TowerHom (K.deg q) (L.deg q)) :
    ∀ q, TowerHom (prevTower K q) (prevTower L q)
  | 0 => mkTowerHom fun _ ↦ 0
  | m + 1 => f m
/-- Commutation of `prevDiff` and `prevHom` along an `IsCochainHom`. -/
theorem prevDiff_prevHom {K L : EtaleCochain.{u}} {f : ∀ q, TowerHom (K.deg q) (L.deg q)}
    (hf : IsCochainHom f) : ∀ q r (y : (prevTower K q).level r),
      (prevDiff L q).app r ((prevHom f q).app r y) = (f q).app r ((prevDiff K q).app r y)
  | 0, r, _ => (map_zero ((f 0).app r)).symm
  | m + 1, r, y => (hf.2 m r y).symm
/-- Induced tower homomorphism on finite-level cohomology along an `IsCochainHom`. -/
def cohomMap {K L : EtaleCochain.{u}} (hK : IsCochainTower K) (hL : IsCochainTower L)
    {f : ∀ q, TowerHom (K.deg q) (L.deg q)} (hf : IsCochainHom f) (q : ℕ) :
    TowerHom (cohomTower K hK q) (cohomTower L hL q) :=
  mkTowerHom fun r ↦ QuotientAddGroup.map
    ((coboundSub K q r).comap (cocycleSub K q r).subtype)
    ((coboundSub L q r).comap (cocycleSub L q r).subtype)
    (AddMonoidHom.mk' (fun z ↦ ⟨(f q).app r z.1, by
      rw [cocycleSub, AddMonoidHom.mem_ker, ← hf.2 q r z.1]
      have hz0 : (K.diff q).app r z.1 = 0 := z.2
      rw [hz0, map_zero]⟩) fun x y ↦ Subtype.ext (map_add ((f q).app r) x.1 y.1))
    (fun z ⟨w, hw⟩ ↦ ⟨(prevHom f q).app r w,
      (prevDiff_prevHom hf q r w).trans (congrArg ((f q).app r) hw)⟩)
/-- `cohomMap` is a compatible `TowerHom` in every degree `q`. -/
theorem isTowerHom_cohomMap {K L : EtaleCochain.{u}} (hK : IsCochainTower K)
    (hL : IsCochainTower L) {f : ∀ q, TowerHom (K.deg q) (L.deg q)} (hf : IsCochainHom f)
    (q : ℕ) : IsTowerHom (cohomMap hK hL hf q) := by
  refine ⟨fun r u ↦ ?_, fun _ ↦ rfl⟩
  obtain ⟨z, rfl⟩ := surjective_cohomMk K q (r + 1) u
  change cohomMk L q r ⟨(f q).app r ((K.deg q).trans r z.1), _⟩ =
    cohomMk L q r ⟨(L.deg q).trans r ((f q).app (r + 1) z.1), _⟩
  exact congrArg (cohomMk L q r) (Subtype.ext ((hf.1 q).1 r z.1))
/-- Induced homomorphism on continuous hypercohomology `ContCohom K k →+ ContCohom L k`. -/
def contCohomMap {K L : EtaleCochain.{u}} {f : ∀ q, TowerHom (K.deg q) (L.deg q)}
    (hf : IsCochainHom f) (k : ℕ) : ContCohom K k →+ ContCohom L k :=
  QuotientAddGroup.map ((coneCobound K k).comap (coneCocycle K k).subtype)
    ((coneCobound L k).comap (coneCocycle L k).subtype)
    (AddMonoidHom.mk'
      (fun p ↦ ⟨(fun r ↦ (f k).app r (p.1.1 r), fun r ↦ (prevHom f k).app r (p.1.2 r)), by
        change coneDiff L k _ = 0
        refine Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)
        · change (L.diff k).app r ((f k).app r (p.1.1 r)) = 0
          have hp1 : (K.diff k).app r (p.1.1 r) = 0 := congrFun (congrArg Prod.fst p.2) r
          rw [← hf.2 k r (p.1.1 r), hp1, map_zero]
        · change shiftMap (L.deg k) (fun s ↦ (f k).app s (p.1.1 s)) r -
            (prevDiff L k).app r ((prevHom f k).app r (p.1.2 r)) = 0
          have hp2 : shiftMap (K.deg k) p.1.1 r - (prevDiff K k).app r (p.1.2 r) = 0 :=
            congrFun (congrArg Prod.snd p.2) r
          rw [shiftMap_towerHom (hf.1 k) p.1.1 r, prevDiff_prevHom hf k r (p.1.2 r),
            ← map_sub, hp2, map_zero]⟩)
      fun p q ↦ Subtype.ext <| Prod.ext (funext fun r ↦ map_add ((f k).app r) _ _)
        (funext fun r ↦ map_add ((prevHom f k).app r) _ _))
    (by
      rintro p hp
      cases k with
      | zero =>
        have hp0 : p.1 = 0 := hp
        change (fun r ↦ (f 0).app r (p.1.1 r), fun r ↦ (prevHom f 0).app r (p.1.2 r)) ∈
          (⊥ : AddSubgroup _)
        rw [hp0]
        exact Prod.ext (funext fun r ↦ map_zero ((f 0).app r)) rfl
      | succ m =>
        obtain ⟨q, hq⟩ := hp
        let p2 : ∀ s, (K.deg m).level s := p.1.2
        refine ⟨(fun r ↦ (f m).app r (q.1 r), fun r ↦ (prevHom f m).app r (q.2 r)),
          Prod.ext (funext fun r ↦ ?_) (funext fun r ↦ ?_)⟩
        · change (L.diff m).app r ((f m).app r (q.1 r)) = (f (m + 1)).app r (p.1.1 r)
          have hq1 : (K.diff m).app r (q.1 r) = p.1.1 r := congrFun (congrArg Prod.fst hq) r
          rw [← hf.2 m r (q.1 r), hq1]
        · change shiftMap (L.deg m) (fun s ↦ (f m).app s (q.1 s)) r -
            (prevDiff L m).app r ((prevHom f m).app r (q.2 r)) = (f m).app r (p2 r)
          have hq2 : shiftMap (K.deg m) q.1 r - (prevDiff K m).app r (q.2 r) = p2 r :=
            congrFun (congrArg Prod.snd hq) r
          rw [shiftMap_towerHom (hf.1 m) q.1 r, prevDiff_prevHom hf m r (q.2 r), ← map_sub, hq2])
/-- Naturality of Jannsen's edge homomorphism `jannsenEdge` along any cochain morphism `f`. -/
theorem jannsenEdge_natural {K L : EtaleCochain.{u}} (hK : IsCochainTower K)
    (hL : IsCochainTower L) {f : ∀ q, TowerHom (K.deg q) (L.deg q)} (hf : IsCochainHom f)
    (k : ℕ) : (projLimMap (cohomMap hK hL hf k) (isTowerHom_cohomMap hK hL hf k)).comp
      (jannsenEdge K hK k) = (jannsenEdge L hL k).comp (contCohomMap hf k) := by
  refine AddMonoidHom.ext fun w ↦ ?_
  obtain ⟨p, rfl⟩ := surjective_contMk K k w
  ext r
  unfold jannsenEdge contCohomMap cohomMap contMk cohomMk projLimMap mkTowerHom
  rfl
/-- Arithmetic predicate stating that every height-one prime of `𝓞 F` dividing `l` lies in `S`. -/
def IsPrimeInverted (F : Type u) [Field F]
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (l : ℕ) :
    Prop := ∀ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F),
      (l : NumberField.RingOfIntegers F) ∈ v.asIdeal → v ∈ S
/-- Enlarging the finite prime set `S ⊆ S'` preserves `IsPrimeInverted`. -/
theorem isPrimeInverted_mono {F : Type u} [Field F]
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))} {l : ℕ}
    (hsub : S ⊆ S') (hInv : IsPrimeInverted F S l) : IsPrimeInverted F S' l :=
  fun v hv ↦ hsub (hInv v hv)
/-- Twist-indexed étale cochain spectrum on `Spec 𝓞_{F, S}` over a number field `F`. -/
structure EtaleTwistSpectrum (F : Type u) [Field F] [NumberField F] : Type (u + 1) where
  /-- Cochain tower computing `(H^q_ét(Spec 𝓞_{F, S}, μ_{l^r}^{⊗ i}))_{r ∈ ℕ}`. -/
  cochain : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) →
    ℕ → ℕ → EtaleCochain.{u}
  /-- Restriction cochain morphism `C^q(Spec 𝓞_{F, S}) → C^q(Spec 𝓞_{F, S'})`. -/
  resMap : ∀ (S S' : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)))
    (l i q : ℕ), TowerHom ((cochain S l i).deg q) ((cochain S' l i).deg q)
/-- Cochain-complex and restriction-morphism axioms for an `EtaleTwistSpectrum`. -/
def IsEtaleSpectrum {F : Type u} [Field F] [NumberField F] (E : EtaleTwistSpectrum F) : Prop :=
  (∀ S l i, IsCochainTower (E.cochain S l i)) ∧
    ∀ S S' l i, S ⊆ S' → IsCochainHom (E.resMap S S' l i)
/-- Low-degree twisted étale finiteness on `Spec 𝓞_{F, S}[1/l]` for `3 ≤ l`, `2 ≤ i`, `q ≤ 1`. -/
def HasTwistFinite {F : Type u} [Field F] [NumberField F] (E : EtaleTwistSpectrum F) : Prop :=
  ∀ S (l : ℕ), Nat.Prime l → 3 ≤ l → IsPrimeInverted F S l →
    ∀ (i : ℕ), 2 ≤ i → ∀ (q : ℕ), q ≤ 1 → ∀ r, Finite (CohomLevel (E.cochain S l i) q r)
/-- Canonical Mittag-Leffler edge isomorphism `H^k_cont ≃+ lim_← H^k_r` under levelwise `Finite`. -/
noncomputable def cochainEdgeEquiv (K : EtaleCochain.{u}) (hK : IsCochainTower K) {k : ℕ}
    (hk : 1 ≤ k) [hfin : ∀ r, Finite (CohomLevel K (k - 1) r)] :
    ContCohom K k ≃+ projLim (cohomTower K hK k) :=
  AddEquiv.ofBijective (jannsenEdge K hK k) (by
    have hse := jannsen_shortExact K hK hk
    have hsub : Subsingleton (R1ProjLim (cohomTower K hK (k - 1))) :=
      @subsingleton_r1ProjLim_of_finite (cohomTower K hK (k - 1)) hfin
    refine ⟨(injective_iff_map_eq_zero (jannsenEdge K hK k)).mpr fun x hx ↦ ?_, hse.2.1⟩
    have hmem : x ∈ (jannsenEdge K hK k).ker := hx
    rw [hse.2.2] at hmem
    obtain ⟨u, rfl⟩ := hmem
    rw [hsub.elim u 0, map_zero])
/-- Evaluation of `cochainEdgeEquiv` agrees with `jannsenEdge`. -/
@[scoped simp] theorem cochainEdgeEquiv_apply (K : EtaleCochain.{u}) (hK : IsCochainTower K)
    {k : ℕ} (hk : 1 ≤ k) [∀ r, Finite (CohomLevel K (k - 1) r)] (x : ContCohom K k) :
    cochainEdgeEquiv K hK hk x = jannsenEdge K hK k x := rfl
/-- Galois and twist functoriality of `cochainEdgeEquiv` along any cochain morphism `f`. -/
theorem cochainEdgeEquiv_natural {K L : EtaleCochain.{u}} (hK : IsCochainTower K)
    (hL : IsCochainTower L) {f : ∀ q, TowerHom (K.deg q) (L.deg q)} (hf : IsCochainHom f) {k : ℕ}
    (hk : 1 ≤ k) [∀ r, Finite (CohomLevel K (k - 1) r)] [∀ r, Finite (CohomLevel L (k - 1) r)]
    (x : ContCohom K k) : projLimMap (cohomMap hK hL hf k) (isTowerHom_cohomMap hK hL hf k)
      (cochainEdgeEquiv K hK hk x) = cochainEdgeEquiv L hL hk (contCohomMap hf k x) :=
  DFunLike.congr_fun (jannsenEdge_natural hK hL hf k) x
/-- Degree bounds `1 ≤ k` and `k - 1 ≤ 1` for `k ∈ ({1, 2} : Set ℕ)`. -/
theorem deg_bounds_of_mem {k : ℕ} (hk : k ∈ ({1, 2} : Set ℕ)) : 1 ≤ k ∧ k - 1 ≤ 1 := by
  rcases hk with rfl | rfl
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
/-- **Jannsen's Continuous Étale Mittag-Leffler Collapse Theorem (Jannsen 1988, Thm. 3.23)**. -/
noncomputable def jannsenContEquiv {F : Type u} [Field F] [NumberField F] (E : EtaleTwistSpectrum F)
    (hE : IsEtaleSpectrum E) (hFin : HasTwistFinite E)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (l : ℕ)
    [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hInv : IsPrimeInverted F S l) (i : ℕ) (hi : 2 ≤ i)
    (k : ℕ) (hk : k ∈ ({1, 2} : Set ℕ)) :
    ContCohom (E.cochain S l i) k ≃+ projLim (cohomTower (E.cochain S l i) (hE.1 S l i) k) :=
  @cochainEdgeEquiv (E.cochain S l i) (hE.1 S l i) k (deg_bounds_of_mem hk).1
    (hFin S l Fact.out hl hInv i hi (k - 1) (deg_bounds_of_mem hk).2)
/-- Vanishing of `R¹ lim_← H^{k-1}` and bijectivity of `jannsenEdge` in degrees `k ∈ {1, 2}`. -/
theorem jannsen_iso_projLim_of_finite {F : Type u} [Field F] [NumberField F]
    (E : EtaleTwistSpectrum F) (hE : IsEtaleSpectrum E) (hFin : HasTwistFinite E)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (l : ℕ)
    [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hInv : IsPrimeInverted F S l) (i : ℕ) (hi : 2 ≤ i)
    (k : ℕ) (hk : k ∈ ({1, 2} : Set ℕ)) :
    Subsingleton (R1ProjLim (cohomTower (E.cochain S l i) (hE.1 S l i) (k - 1))) ∧
      Function.Bijective (jannsenEdge (E.cochain S l i) (hE.1 S l i) k) :=
  ⟨@subsingleton_r1ProjLim_of_finite _
      (hFin S l Fact.out hl hInv i hi (k - 1) (deg_bounds_of_mem hk).2),
    (jannsenContEquiv E hE hFin S l hl hInv i hi k hk).bijective⟩
/-- Degree-`1` specialization of Jannsen's Mittag-Leffler collapse on `Spec 𝓞_{F, S}`. -/
theorem jannsen_iso_deg_one {F : Type u} [Field F] [NumberField F] (E : EtaleTwistSpectrum F)
    (hE : IsEtaleSpectrum E) (hFin : HasTwistFinite E)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (l : ℕ)
    [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hInv : IsPrimeInverted F S l) (i : ℕ) (hi : 2 ≤ i) :
    Subsingleton (R1ProjLim (cohomTower (E.cochain S l i) (hE.1 S l i) 0)) ∧
      Function.Bijective (jannsenEdge (E.cochain S l i) (hE.1 S l i) 1) :=
  jannsen_iso_projLim_of_finite E hE hFin S l hl hInv i hi 1 (Set.mem_insert 1 {2})
/-- Degree-`2` specialization of Jannsen's Mittag-Leffler collapse on `Spec 𝓞_{F, S}`. -/
theorem jannsen_iso_deg_two {F : Type u} [Field F] [NumberField F] (E : EtaleTwistSpectrum F)
    (hE : IsEtaleSpectrum E) (hFin : HasTwistFinite E)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))) (l : ℕ)
    [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hInv : IsPrimeInverted F S l) (i : ℕ) (hi : 2 ≤ i) :
    Subsingleton (R1ProjLim (cohomTower (E.cochain S l i) (hE.1 S l i) 1)) ∧
      Function.Bijective (jannsenEdge (E.cochain S l i) (hE.1 S l i) 2) :=
  jannsen_iso_projLim_of_finite E hE hFin S l hl hInv i hi 2
    (Set.mem_insert_of_mem 1 (Set.mem_singleton 2))
/-- Compatibility of `jannsenContEquiv` with enlargement of the `S`-integer prime set `S ⊆ S'`. -/
theorem jannsenContEquiv_res {F : Type u} [Field F] [NumberField F] (E : EtaleTwistSpectrum F)
    (hE : IsEtaleSpectrum E) (hFin : HasTwistFinite E)
    {S S' : Finset (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F))}
    (hsub : S ⊆ S') (l : ℕ) [Fact (Nat.Prime l)] (hl : 3 ≤ l) (hInv : IsPrimeInverted F S l)
    (i : ℕ) (hi : 2 ≤ i) (k : ℕ) (hk : k ∈ ({1, 2} : Set ℕ))
    (x : ContCohom (E.cochain S l i) k) :
    projLimMap (cohomMap (hE.1 S l i) (hE.1 S' l i) (hE.2 S S' l i hsub) k)
        (isTowerHom_cohomMap (hE.1 S l i) (hE.1 S' l i) (hE.2 S S' l i hsub) k)
        (jannsenContEquiv E hE hFin S l hl hInv i hi k hk x) =
      jannsenContEquiv E hE hFin S' l hl (isPrimeInverted_mono hsub hInv) i hi k hk
        (contCohomMap (hE.2 S S' l i hsub) k x) :=
  DFunLike.congr_fun (jannsenEdge_natural (hE.1 S l i) (hE.1 S' l i) (hE.2 S S' l i hsub) k) x

end JannsenContinuousEtale

/-! ### 5. Non-Scalar Finite Ground Realizations and Infinite Sharpness Counterexample -/

section GroundRealizations

/-- Height-one prime `(p) ∈ HeightOneSpectrum (𝓞 ℚ)` attached to a rational prime `p`. -/
noncomputable def ratPrimeAt (p : ℕ) [hp : Fact (Nat.Prime p)] :
    IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers ℚ) :=
  IsDedekindDomain.HeightOneSpectrum.comap Rat.ringOfIntegersEquiv.toRingHom
    Rat.ringOfIntegersEquiv.surjective
    { asIdeal := Ideal.span {(p : ℤ)}
      isPrime := by
        rw [Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hp.out.ne_zero),
          Int.prime_iff_natAbs_prime, Int.natAbs_natCast]
        exact hp.out
      ne_bot := (Ideal.span_singleton_eq_bot.not).mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero) }
private theorem int_primeIdeal_eq_span (p : ℕ) [hp : Fact (Nat.Prime p)] (I : Ideal ℤ)
    [hI : I.IsPrime] (hmem : (p : ℤ) ∈ I) : I = Ideal.span {(p : ℤ)} := by
  refine le_antisymm (fun x hx ↦ ?_) fun y hy ↦ by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hy
    exact I.mul_mem_right c hmem
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.out.pos
  let m : ℕ := (x % (p : ℤ)).toNat
  have hm_eq : (m : ℤ) = x % (p : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hp_pos))
  have hm_lt : m < p := by
    have hlt := Int.emod_lt_of_pos x hp_pos
    omega
  have hed := Int.mul_ediv_add_emod x (p : ℤ)
  have hm_mem : (m : ℤ) ∈ I := by
    have hdiv : (m : ℤ) = x - (p : ℤ) * (x / (p : ℤ)) := by omega
    exact hdiv ▸ I.sub_mem hx (I.mul_mem_right (x / (p : ℤ)) hmem)
  by_cases hm0 : m = 0
  · exact Ideal.mem_span_singleton.mpr ⟨x / (p : ℤ), by omega⟩
  · exfalso
    have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
      omega
    have hg := Nat.gcd_eq_gcd_ab p m
    rw [hcop.gcd_eq_one] at hg
    have hg1 : (1 : ℤ) = (p : ℤ) * p.gcdA m + (m : ℤ) * p.gcdB m := hg
    have hone : (1 : ℤ) ∈ I :=
      hg1.symm ▸ I.add_mem (I.mul_mem_right _ hmem) (I.mul_mem_right _ hm_mem)
    exact hI.ne_top (Ideal.eq_top_of_isUnit_mem I hone isUnit_one)
/-- Over `ℚ`, `{ratPrimeAt p}` inverts `p`, whereas `∅` does not invert `p`. -/
theorem isPrimeInverted_rat_at (p : ℕ) [hp : Fact (Nat.Prime p)] :
    IsPrimeInverted ℚ {ratPrimeAt p} p ∧ ¬ IsPrimeInverted ℚ ∅ p := by
  refine ⟨fun v hv ↦ Finset.mem_singleton.mpr ?_, fun hemp ↦ ?_⟩
  · let I : Ideal ℤ := Ideal.comap Rat.ringOfIntegersEquiv.symm.toRingHom v.asIdeal
    have hIp : I.IsPrime := Ideal.IsPrime.comap Rat.ringOfIntegersEquiv.symm.toRingHom
    have hp_mem : (p : ℤ) ∈ I := by
      change Rat.ringOfIntegersEquiv.symm (p : ℤ) ∈ v.asIdeal
      rwa [map_natCast]
    have hideal : I = Ideal.span {(p : ℤ)} := @int_primeIdeal_eq_span p hp I hIp hp_mem
    ext x
    change x ∈ v.asIdeal ↔ Rat.ringOfIntegersEquiv x ∈ Ideal.span {(p : ℤ)}
    rw [← hideal]
    change x ∈ v.asIdeal ↔ Rat.ringOfIntegersEquiv.symm (Rat.ringOfIntegersEquiv x) ∈ v.asIdeal
    rw [Rat.ringOfIntegersEquiv.symm_apply_apply]
  · have hmem : (p : NumberField.RingOfIntegers ℚ) ∈ (ratPrimeAt p).asIdeal := by
      change Rat.ringOfIntegersEquiv (p : NumberField.RingOfIntegers ℚ) ∈ Ideal.span {(p : ℤ)}
      rw [map_natCast]
      exact Ideal.subset_span (Set.mem_singleton (p : ℤ))
    exact Finset.notMem_empty (ratPrimeAt p) (hemp (ratPrimeAt p) hmem)
/-- Direct `IsPrimeInverted` producer over `ℚ` at `{ratPrimeAt p}`. -/
theorem isPrimeInverted_rat_singleton (p : ℕ) [hp : Fact (Nat.Prime p)] :
    IsPrimeInverted ℚ {ratPrimeAt p} p := (isPrimeInverted_rat_at p).1
/-- Non-scalar nilpotent-shear endomorphism `(u, v) ↦ (u + 3 * v, 0)` on `ZMod 9 × ZMod 9`. -/
def mod9ShearHom : ZMod 9 × ZMod 9 →+ ZMod 9 × ZMod 9 :=
  AddMonoidHom.mk' (fun p ↦ (p.1 + 3 * p.2, 0)) fun _ _ ↦ by
    simp [mul_add, add_assoc, add_left_comm]
/-- First closed finite ground `ProjectiveTower` on `ZMod 9 × ZMod 9` (`l = 3, i = 2`). -/
def mod9ShearTower : ProjectiveTower.{0} :=
  { level := fun _ ↦ ZMod 9 × ZMod 9, trans := fun _ ↦ mod9ShearHom }
private theorem transLe_mod9Shear_eq :
    ∀ {r t : ℕ} (hrt : r ≤ t), r + 1 ≤ t → ∀ p : mod9ShearTower.level t,
      (transLe mod9ShearTower r t hrt p : ZMod 9 × ZMod 9) = mod9ShearHom p
  | r, 0, _, ht, _ => absurd ht (Nat.not_succ_le_zero r)
  | r, s + 1, hrt, ht, p => by
    by_cases hs : r + 1 ≤ s
    · refine (congrArg (fun f : _ →+ _ ↦ (f p : ZMod 9 × ZMod 9))
        (transLe_succ_right mod9ShearTower r s (by omega) hrt)).trans ?_
      refine (transLe_mod9Shear_eq (by omega) hs (mod9ShearTower.trans s p)).trans ?_
      let q : ZMod 9 × ZMod 9 := p
      exact Prod.ext (by
        change (q.1 + 3 * q.2) + 3 * 0 = q.1 + 3 * q.2
        ring) rfl
    · obtain rfl : r = s := by omega
      exact congrArg (fun f : _ →+ _ ↦ (f p : ZMod 9 × ZMod 9)) (transLe_succ mod9ShearTower r hrt)
private theorem mod9Shear_stab (r t : ℕ) (hrt : r ≤ t) (ht : r + 1 ≤ t) :
    (transLe mod9ShearTower r t hrt).range =
      (transLe mod9ShearTower r (r + 1) (Nat.le_add_right r 1)).range :=
  AddSubgroup.ext fun _ ↦ ⟨fun ⟨p, hp⟩ ↦ ⟨(p : ZMod 9 × ZMod 9),
      (transLe_mod9Shear_eq (Nat.le_add_right r 1) (le_refl _) (p : ZMod 9 × ZMod 9)).trans
        ((transLe_mod9Shear_eq hrt ht p).symm.trans hp)⟩,
    fun ⟨p, hp⟩ ↦ ⟨(p : ZMod 9 × ZMod 9), (transLe_mod9Shear_eq hrt ht (p : ZMod 9 × ZMod 9)).trans
      ((transLe_mod9Shear_eq (Nat.le_add_right r 1) (le_refl _) p).symm.trans hp)⟩⟩
/-- Uniform one-step strict image stabilization `IsStrictStab` (`d = 1`) for `mod9ShearTower`. -/
theorem isStrictStab_mod9Shear : IsStrictStab mod9ShearTower := ⟨1, mod9Shear_stab⟩
/-- First-factor tower on `ZMod 9` with identity transition for the exact ground extension. -/
def mod9BaseTower : ProjectiveTower.{0} := { level := fun _ ↦ ZMod 9, trans := fun _ ↦ .id _ }
/-- Nilpotent quotient tower on `ZMod 9` with `0` transition (`(0, v) ↦ 0` in `mod9ShearTower`). -/
def mod9QuotTower : ProjectiveTower.{0} := { level := fun _ ↦ ZMod 9, trans := fun _ ↦ 0 }
/-- Left inclusion `u ↦ (u, 0)` from `mod9BaseTower` into `mod9ShearTower`. -/
def mod9InlHom : TowerHom mod9BaseTower mod9ShearTower := mkTowerHom fun _ ↦ .inl _ _
/-- Right projection `(u, v) ↦ v` from `mod9ShearTower` onto `mod9QuotTower`. -/
def mod9SndHom : TowerHom mod9ShearTower mod9QuotTower := mkTowerHom fun _ ↦ .snd _ _
/-- Ground short exact sequence `0 → mod9BaseTower → mod9ShearTower → mod9QuotTower → 0`. -/
theorem isExactTower_mod9 : IsExactTower mod9InlHom mod9SndHom :=
  ⟨fun _ _ _ h ↦ (Prod.mk.inj h).1, fun _ y ↦ ⟨(0, y), rfl⟩,
    fun _ ↦ AddSubgroup.ext fun p ↦ ⟨fun hp ↦ ⟨p.1, Prod.ext rfl (Eq.symm hp)⟩,
      fun ⟨_, hu⟩ ↦ (Prod.mk.inj hu).2.symm⟩⟩
/-- `mod9BaseTower` is levelwise surjective (`IsSurjTower` ground producer). -/
theorem isSurjTower_mod9Base : IsSurjTower mod9BaseTower := fun _ y ↦ ⟨y, rfl⟩
/-- `mod9QuotTower` is one-step nilpotent (`IsNilpotentTower` ground producer). -/
theorem isNilpotentTower_mod9Quot : IsNilpotentTower mod9QuotTower :=
  fun r ↦ ⟨r + 1, Nat.le_succ r, transLe_succ mod9QuotTower r (Nat.le_succ r)⟩
/-- Non-scalar degree coboundary `(u, v) ↦ (3 * u, 0)` on `ZMod 9 × ZMod 9`. -/
def mod9DiffHom : ZMod 9 × ZMod 9 →+ ZMod 9 × ZMod 9 :=
  AddMonoidHom.mk' (fun p ↦ (3 * p.1, 0)) fun _ _ ↦ by simp [mul_add]
/-- First closed `TowerHom` producer on `mod9ShearTower`. -/
def mod9TowerMor : TowerHom mod9ShearTower mod9ShearTower := mkTowerHom fun _ ↦ mod9DiffHom
/-- First closed finite ground `EtaleCochain` on `ZMod 9 × ZMod 9`. -/
def mod9Cochain : EtaleCochain.{0} :=
  { deg := fun _ ↦ mod9ShearTower, diff := fun _ ↦ mod9TowerMor }
/-- First closed ground `EtaleTwistSpectrum ℚ` realized by `mod9Cochain`. -/
def ratMod9Spec : EtaleTwistSpectrum ℚ :=
  { cochain := fun _ _ _ ↦ mod9Cochain, resMap := fun _ _ _ _ _ ↦ mkTowerHom fun _ ↦ mod9ShearHom }
/-- `ratMod9Spec` satisfies the `IsEtaleSpectrum` cochain and restriction axioms. -/
theorem isEtaleSpectrum_ratMod9 : IsEtaleSpectrum ratMod9Spec := by
  have h33 : (3 : ZMod 9) * 3 = 0 := rfl
  have hcomm : ∀ p : ZMod 9 × ZMod 9, mod9DiffHom (mod9ShearHom p) = mod9ShearHom (mod9DiffHom p) :=
    fun p ↦ Prod.ext (by
      change 3 * (p.1 + 3 * p.2) = 3 * p.1 + 3 * 0
      rw [mul_add, ← mul_assoc, h33, zero_mul, mul_zero]) rfl
  have hsq : ∀ p : ZMod 9 × ZMod 9, mod9DiffHom (mod9DiffHom p) = 0 := fun p ↦ Prod.ext (by
    change 3 * (3 * p.1) = 0
    rw [← mul_assoc, h33, zero_mul]) rfl
  exact ⟨fun _ _ _ ↦ ⟨fun _ ↦ ⟨fun _ ↦ hcomm, fun _ ↦ rfl⟩, fun _ _ ↦ hsq⟩,
    fun _ _ _ _ _ ↦ ⟨fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ p ↦ (hcomm p).symm⟩⟩
/-- Direct `IsCochainTower` ground producer on `mod9Cochain`. -/
theorem isCochainTower_mod9 : IsCochainTower mod9Cochain := isEtaleSpectrum_ratMod9.1 ∅ 3 2
/-- Direct `IsCochainHom` ground producer on `ratMod9Spec.resMap`. -/
theorem isCochainHom_ratMod9_res : IsCochainHom (ratMod9Spec.resMap ∅ ∅ 3 2) :=
  isEtaleSpectrum_ratMod9.2 ∅ ∅ 3 2 (Finset.Subset.refl ∅)
/-- Direct `HasTwistFinite` ground producer on `ratMod9Spec`. -/
theorem hasTwistFinite_ratMod9 : HasTwistFinite ratMod9Spec := fun _ _ _ _ _ _ _ q _ r ↦
  @Finite.of_surjective _ _ (@Subtype.finite (ZMod 9 × ZMod 9) inferInstance _)
    (cohomMk mod9Cochain q r) (surjective_cohomMk mod9Cochain q r)
/-- Closed ground verification of `mod9ShearTower` and `ratMod9Spec` at `(l, i) = (3, 2)`. -/
theorem ground_ratMod9_realization :
    Nat.card (mod9ShearTower.level 0) = 81 ∧ Nat.card (mod9ShearTower.trans 0).range = 9 ∧
      (transLe mod9ShearTower 0 2 (by decide)).range =
        (transLe mod9ShearTower 0 1 (by decide)).range ∧
      Function.Bijective
        (jannsenEdge (ratMod9Spec.cochain {ratPrimeAt (p := 3) (hp := ⟨by decide⟩)} 3 2)
          (isEtaleSpectrum_ratMod9.1 {ratPrimeAt (p := 3) (hp := ⟨by decide⟩)} 3 2) 2) := by
  have hequiv : ZMod 9 ≃ (mod9ShearTower.trans 0).range :=
    { toFun := fun x ↦ ⟨(x, 0), (x, 0), Prod.ext (by
        change x + 3 * 0 = x
        ring) rfl⟩
      invFun := fun y ↦ y.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨_, b⟩, ⟨⟨_, _⟩, huv⟩⟩ ↦ Subtype.ext <| by
        obtain rfl : b = 0 := (Prod.mk.inj huv).2.symm
        rfl }
  have hp3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨(Nat.card_prod (ZMod 9) (ZMod 9)).trans (by rw [Nat.card_zmod]),
    (Nat.card_congr hequiv).symm.trans (Nat.card_zmod 9),
    mod9Shear_stab 0 2 (by decide) (by decide),
    (@jannsen_iso_deg_two ℚ _ _ ratMod9Spec isEtaleSpectrum_ratMod9 hasTwistFinite_ratMod9
      {ratPrimeAt 3} 3 hp3 (by decide) (isPrimeInverted_rat_singleton 3) 2 (by decide)).2⟩
/-- Closed ground verification of `mod9TowerMor`, `mod9Cochain`, and `ratMod9Spec.resMap`. -/
theorem ground_ratMod9_fields :
    mod9TowerMor.step 0 (1, 0) = (3, 0) ∧ (mod9Cochain.diff 0).app 0 (1, 0) = (3, 0) ∧
      (ratMod9Spec.resMap ∅ ∅ 3 2 0).app 0 (0, 1) = (3, 0) ∧
      Subsingleton (R1ProjLim mod9ShearTower) :=
  ⟨rfl, rfl, rfl, @subsingleton_r1ProjLim_of_finite mod9ShearTower fun _ ↦
    (inferInstance : Finite (ZMod 9 × ZMod 9))⟩
/-- Non-scalar two-step shear endomorphism `(u, v) ↦ (2 * u + v, 5 * v)` on `ZMod 25 × ZMod 25`. -/
def mod25ShearHom : ZMod 25 × ZMod 25 →+ ZMod 25 × ZMod 25 :=
  AddMonoidHom.mk' (fun p ↦ (2 * p.1 + p.2, 5 * p.2)) fun _ _ ↦ by
    simp [mul_add, add_assoc, add_left_comm]
/-- Second closed finite ground `ProjectiveTower` on `ZMod 25 × ZMod 25` (`l = 5, i = 3`). -/
def mod25ShearTower : ProjectiveTower.{0} :=
  { level := fun _ ↦ ZMod 25 × ZMod 25, trans := fun _ ↦ mod25ShearHom }
/-- Non-scalar degree coboundary `(u, v) ↦ (5 * v, 15 * v)` commuting with `mod25ShearHom`. -/
def mod25DiffHom : ZMod 25 × ZMod 25 →+ ZMod 25 × ZMod 25 :=
  AddMonoidHom.mk' (fun p ↦ (5 * p.2, 15 * p.2)) fun _ _ ↦ by simp [mul_add]
/-- Second closed `TowerHom` producer on `mod25ShearTower`. -/
def mod25TowerMor : TowerHom mod25ShearTower mod25ShearTower := mkTowerHom fun _ ↦ mod25DiffHom
/-- Second closed finite ground `EtaleCochain` on `ZMod 25 × ZMod 25`. -/
def mod25Cochain : EtaleCochain.{0} :=
  { deg := fun _ ↦ mod25ShearTower, diff := fun _ ↦ mod25TowerMor }
/-- Second closed ground `EtaleTwistSpectrum ℚ` realized by `mod25Cochain`. -/
def ratMod25Spec : EtaleTwistSpectrum ℚ where
  cochain _ _ _ := mod25Cochain
  resMap _ _ _ _ _ := mkTowerHom fun _ ↦ mod25ShearHom
/-- `ratMod25Spec` satisfies the `IsEtaleSpectrum` cochain and restriction axioms. -/
theorem isEtaleSpectrum_ratMod25 : IsEtaleSpectrum ratMod25Spec := by
  have h5_15 : (5 : ZMod 25) * 15 = 0 := rfl
  have h15_15 : (15 : ZMod 25) * 15 = 0 := rfl
  have hcomm : ∀ p : ZMod 25 × ZMod 25,
      mod25DiffHom (mod25ShearHom p) = mod25ShearHom (mod25DiffHom p) := fun p ↦ Prod.ext
    (by change 5 * (5 * p.2) = 2 * (5 * p.2) + 15 * p.2
        ring)
    (by change 15 * (5 * p.2) = 5 * (15 * p.2)
        ring)
  have hsq : ∀ p : ZMod 25 × ZMod 25, mod25DiffHom (mod25DiffHom p) = 0 := fun p ↦ Prod.ext
    (by change 5 * (15 * p.2) = 0
        rw [← mul_assoc, h5_15, zero_mul])
    (by change 15 * (15 * p.2) = 0
        rw [← mul_assoc, h15_15, zero_mul])
  exact ⟨fun _ _ _ ↦ ⟨fun _ ↦ ⟨fun _ ↦ hcomm, fun _ ↦ rfl⟩, fun _ _ ↦ hsq⟩,
    fun _ _ _ _ _ ↦ ⟨fun _ ↦ ⟨fun _ _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ p ↦ (hcomm p).symm⟩⟩
/-- Closed ground verification of `mod25ShearTower` and `ratMod25Spec` at `(l, i) = (5, 3)`. -/
theorem ground_ratMod25_realization :
    Nat.card (mod25ShearTower.level 0) = 625 ∧
      (transLe mod25ShearTower 0 2 (by decide)).range ≠
        (transLe mod25ShearTower 0 1 (by decide)).range ∧
      (transLe mod25ShearTower 0 3 (by decide)).range =
        (transLe mod25ShearTower 0 2 (by decide)).range ∧
      Function.Bijective
        (jannsenEdge (ratMod25Spec.cochain {ratPrimeAt (p := 5) (hp := ⟨by decide⟩)} 5 3)
          (isEtaleSpectrum_ratMod25.1 {ratPrimeAt (p := 5) (hp := ⟨by decide⟩)} 5 3) 1) := by
  have h55 : (5 : ZMod 25) * 5 = 0 := rfl
  have h176 : (176 : ZMod 25) = 1 := rfl
  have hneq : (transLe mod25ShearTower 0 2 (by decide)).range ≠
      (transLe mod25ShearTower 0 1 (by decide)).range := fun heq ↦ by
    have hmem1 : ((1 : ZMod 25), (5 : ZMod 25)) ∈
        (transLe mod25ShearTower 0 1 (by decide)).range := ⟨(0, 1), rfl⟩
    rw [← heq] at hmem1
    obtain ⟨p, hp⟩ := hmem1
    let p0 : ZMod 25 × ZMod 25 := p
    rw [transLe_succ_right mod25ShearTower 0 1 (by decide) (by decide),
      transLe_succ mod25ShearTower 0 (by decide), AddMonoidHom.comp_apply] at hp
    have h2 : (5 : ZMod 25) * (5 * p0.2) = 5 := congrArg Prod.snd hp
    rw [← mul_assoc, h55, zero_mul] at h2
    exact absurd h2 (by decide)
  have hstab2 : (transLe mod25ShearTower 0 3 (by decide)).range =
      (transLe mod25ShearTower 0 2 (by decide)).range := by
    ext x
    simp only [AddMonoidHom.mem_range]
    refine ⟨fun ⟨p, hp⟩ ↦ ⟨mod25ShearTower.trans 2 p, hp⟩, fun ⟨p, hp⟩ ↦ ?_⟩
    let p0 : ZMod 25 × ZMod 25 := p
    refine ⟨((22 * (4 * p0.1 + 7 * p0.2), 0) : mod25ShearTower.level 3), ?_⟩
    rw [← hp, transLe_succ_right mod25ShearTower 0 2 (by decide) (by decide),
      transLe_succ_right mod25ShearTower 0 1 (by decide) (by decide),
      transLe_succ mod25ShearTower 0 (by decide)]
    refine Prod.ext ?_ ?_
    · have hcalc : (176 : ZMod 25) * (4 * p0.1 + 7 * p0.2) = 2 * (2 * p0.1 + p0.2) + 5 * p0.2 := by
        rw [h176, one_mul]
        ring
      exact (by ring : 2 * (2 * (2 * (22 * (4 * p0.1 + 7 * p0.2)) + 0) + 5 * 0) + 5 * 0 =
        176 * (4 * p0.1 + 7 * p0.2)).trans hcalc
    · change 5 * (5 * (5 * (0 : ZMod 25))) = 5 * (5 * p0.2)
      rw [mul_zero, mul_zero, mul_zero, ← mul_assoc, h55, zero_mul]
  have hFin : HasTwistFinite ratMod25Spec := fun _ _ _ _ _ _ _ q _ r ↦
    @Finite.of_surjective _ _ (@Subtype.finite (ZMod 25 × ZMod 25) inferInstance _)
      (cohomMk mod25Cochain q r) (surjective_cohomMk mod25Cochain q r)
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨(Nat.card_prod (ZMod 25) (ZMod 25)).trans (by rw [Nat.card_zmod]), hneq, hstab2,
    (@jannsen_iso_deg_one ℚ _ _ ratMod25Spec isEtaleSpectrum_ratMod25 hFin
      {ratPrimeAt 5} 5 hp5 (by decide) (isPrimeInverted_rat_singleton 5) 3 (by decide)).2⟩
/-- Closed ground verification of `mod25TowerMor`, `mod25Cochain`, and `ratMod25Spec.resMap`. -/
theorem ground_ratMod25_fields :
    mod25TowerMor.step 0 (0, 1) = (0, 0) ∧ (mod25Cochain.diff 0).app 0 (0, 1) = (5, 15) ∧
      (ratMod25Spec.resMap ∅ ∅ 5 3 0).app 0 (0, 1) = (1, 5) ∧
      Subsingleton (R1ProjLim mod25ShearTower) :=
  ⟨Prod.ext rfl rfl, rfl, rfl, @subsingleton_r1ProjLim_of_finite mod25ShearTower fun _ ↦
    (inferInstance : Finite (ZMod 25 × ZMod 25))⟩
/-- Non-scalar upper-triangular shear `(u, v) ↦ (3 * u + v, 5 * v)` on `ℤ × ℤ`. -/
def intShearHom : ℤ × ℤ →+ ℤ × ℤ :=
  AddMonoidHom.mk' (fun p ↦ (3 * p.1 + p.2, 5 * p.2)) fun _ _ ↦ by
    simp [mul_add, add_assoc, add_left_comm]
/-- Infinite rank-two upper-triangular shear `ProjectiveTower` on `ℤ × ℤ`. -/
def intShearTower : ProjectiveTower.{0} := { level := fun _ ↦ ℤ × ℤ, trans := fun _ ↦ intShearHom }
/-- Non-constant integer thread `r ↦ (r, 1)` witnessing nontriviality of `R1ProjLim`. -/
def intShearThread (r : ℕ) : intShearTower.level r := ((r : ℤ), 1)
private theorem snd_transLe_intShear : ∀ (m : ℕ) (h : 0 ≤ m) (z : intShearTower.level m),
    (transLe intShearTower 0 m h z).2 = (5 : ℤ) ^ m * z.2
  | 0, _, z => (one_mul z.2).symm
  | m + 1, h, z => by
    rw [transLe_succ_right intShearTower 0 m (Nat.zero_le m) h, AddMonoidHom.comp_apply,
      snd_transLe_intShear m (Nat.zero_le m) (intShearTower.trans m z)]
    change (5 : ℤ) ^ m * (5 * z.2) = (5 : ℤ) ^ (m + 1) * z.2
    ring
private theorem pow_five_gt : ∀ n : ℕ, n < 5 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := pow_five_gt n
    rw [Nat.pow_succ]
    omega
/-- **Sharpness of `[Finite]`**: `intShearTower` is not Mittag-Leffler and has `R1ProjLim ≠ 0`. -/
theorem nontrivial_r1ProjLim_int_shear :
    ¬ IsMittagLeffler intShearTower ∧ intShearTower.trans 0 (1, 1) = (4, 5) ∧
      intShearThread ∉ (shiftMap intShearTower).range ∧
      ¬ Subsingleton (R1ProjLim intShearTower) := by
  have hnml : ¬ IsMittagLeffler intShearTower := fun hML ↦ by
    obtain ⟨s, hs0, hstab⟩ := hML 0
    have hmem : transLe intShearTower 0 s hs0 (0, 1) ∈
        (transLe intShearTower 0 (s + 1) (Nat.zero_le (s + 1))).range := by
      rw [hstab (s + 1) (Nat.zero_le (s + 1)) (Nat.le_succ s)]
      exact ⟨(0, 1), rfl⟩
    obtain ⟨z, hz⟩ := hmem
    have hsnd := congrArg Prod.snd hz
    rw [snd_transLe_intShear (s + 1) (Nat.zero_le (s + 1)) z,
      snd_transLe_intShear s hs0 (0, 1)] at hsnd
    have heq : (5 : ℤ) ^ s * (5 * z.2) = (5 : ℤ) ^ s * 1 :=
      (by ring : (5 : ℤ) ^ s * (5 * z.2) = (5 : ℤ) ^ (s + 1) * z.2).trans hsnd
    have h5z : 5 * z.2 = 1 := mul_left_cancel₀ (pow_ne_zero s (by decide)) heq
    omega
  have hnmem : intShearThread ∉ (shiftMap intShearTower).range := by
    rintro ⟨x, hx⟩
    let y : ℕ → ℤ := fun r ↦ (x r).2
    have hstep : ∀ r, 4 * y r + 1 = 5 * (4 * y (r + 1) + 1) := fun r ↦ by
      have hr : y r - 5 * y (r + 1) = 1 := congrArg Prod.snd (congrFun hx r)
      omega
    have hiter : ∀ m : ℕ, 4 * y 0 + 1 = (5 : ℤ) ^ m * (4 * y m + 1) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [ih, hstep m]
        ring
    let K : ℕ := (4 * y 0 + 1).natAbs
    have hK_eq := hiter K
    have hy0_ne : 4 * y 0 + 1 ≠ 0 := by omega
    have hyK_ne : 4 * y K + 1 ≠ 0 := fun h0 ↦ hy0_ne (hK_eq.trans (by rw [h0, mul_zero]))
    have h5abs : ((5 : ℤ)).natAbs = 5 := rfl
    have habs : K = 5 ^ K * (4 * y K + 1).natAbs := by
      have h1 := congrArg Int.natAbs hK_eq
      rwa [Int.natAbs_mul, Int.natAbs_pow, h5abs] at h1
    have hmul := Nat.le_mul_of_pos_right (5 ^ K) (Int.natAbs_pos.mpr hyK_ne)
    rw [← habs] at hmul
    have hgt := pow_five_gt K
    omega
  exact ⟨hnml, rfl, hnmem,
    fun hsub ↦ hnmem ((subsingleton_r1ProjLim_iff intShearTower).mp hsub intShearThread)⟩
end GroundRealizations
end
end AlgebraicGeometry.EtaleCohomology.JannsenMittagLeffler
