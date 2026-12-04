module

public import PaperLib.Algebra.YangBaxter.SetTheoretic
public import PaperLib.GroupTheory.Semigroup.ReesQuotient

/-!
# Set-Theoretic Solutions of the Pentagon Equation

This module develops the foundational theory of set-theoretic solutions of the pentagon equation
$s_{23} \circ s_{13} \circ s_{12} = s_{12} \circ s_{23}$ on a set $S$, reusing the triple-action
maps, commutativity predicate, and solution equivalences from `YangBaxter` together with the
left-zero semigroup theory from `Semigroup`.

## Main declarations

- `Pentagon.IsSolution`, `Pentagon.mul`, `Pentagon.theta`, `Pentagon.isSolution_iff_equations`,
  `Pentagon.toSemigroup`, `Pentagon.solOrder`: the set-theoretic pentagon equation, component
  operations $x \cdot y = (s(x, y))_1$ and $\theta_x(y) = (s(x, y))_2$, equational
  characterization, underlying semigroup structure, and order of a bijective solution.
- `Pentagon.IsWeakCommutative`, `Pentagon.isCommutative_iff_equations`,
  `Pentagon.isCommutative_iff_isWeakCommutative`, `Pentagon.IsNondegenerate`,
  `Pentagon.thetaPerm`, `Pentagon.assocPermGroup`: weak commutative semigroups, commutativity
  characterizations (note that `isCommutative_iff_equations` holds for arbitrary maps
  $S \times S \to S \times S$ without requiring `IsSolution`), non-degeneracy, and the associated
  permutation group $\mathcal{G}(S, s) \le \mathrm{Perm}(S)$.
- `Pentagon.SolEquiv.isSolution_iff`, `Pentagon.SolEquiv.isCommutative_iff`,
  `Pentagon.SolEquiv.isNondegenerate_iff`, `Pentagon.SolEquiv.solOrder_eq`,
  `Pentagon.SolEquiv.toSemigroupMulEquiv`, `Pentagon.SolEquiv.assocPermGroupMulEquiv`: invariance
  and isomorphism transport along `YangBaxter.SolEquiv`.
- `Pentagon.IsSubsolution`, `Pentagon.IsSubsolution.restrictMap`,
  `Pentagon.isSolution_restrictMap_iff`, `Pentagon.IsSubsolution.isSolution_restrictMap`,
  `Pentagon.isSubsolution_iff_subsemigroup_and_theta`: subsolutions and their characterization as
  $\theta$-closed subsemigroups.
- `Pentagon.isCommutative_of_involutive`, `Pentagon.isNondegenerate_of_involutive`,
  `Pentagon.isCommutative_of_mul_eq_fst`, `Pentagon.isCommutative_of_isLeftZeroSemigroup`,
  `Pentagon.bijective_iff_isNondegenerate_of_mul_eq_fst`,
  `Pentagon.isSubsolution_of_invariant_of_mul_eq_fst`: involutive solutions (always commutative
  and non-degenerate) and solutions on left-zero semigroups (commutative without needing
  `IsSolution`, bijective iff non-degenerate, and invariant under $\mathcal{G}(S, s)$-orbits).
- `Pentagon.idemEndMap`, `Pentagon.elemAbelianTwoMap`,
  `Pentagon.assocPermGroupElemAbelianTwoMapMulEquiv`, `Pentagon.commIdemMap`: standard
  constructions from idempotent semigroup endomorphisms, elementary abelian $2$-groups, and
  commuting idempotent maps, together with concrete `[Nontrivial]` positive and negative
  separation witnesses.
-/

@[expose] public section

namespace Pentagon

/-! ### Section 1: Pentagon Equation, Component Operations, and Equations Characterization -/

section Core
variable {S : Type*}

/-- A map $s : S \times S \to S \times S$ satisfies the set-theoretic pentagon equation if
$s_{23} \circ s_{13} \circ s_{12} = s_{12} \circ s_{23}$ on $S \times S \times S$. -/
def IsSolution (s : S × S → S × S) : Prop :=
  YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
    YangBaxter.map12 s ∘ YangBaxter.map23 s

lemma isSolution_def (s : S × S → S × S) :
    IsSolution s =
      (YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
        YangBaxter.map12 s ∘ YangBaxter.map23 s) := rfl

@[simp, grind =]
lemma isSolution_iff (s : S × S → S × S) :
    IsSolution s ↔
      YangBaxter.map23 s ∘ YangBaxter.map13 s ∘ YangBaxter.map12 s =
        YangBaxter.map12 s ∘ YangBaxter.map23 s := Iff.rfl

/-- Pointwise characterization of `Pentagon.IsSolution` on triples in $S \times S \times S$. -/
theorem isSolution_iff_forall (s : S × S → S × S) :
    IsSolution s ↔ ∀ x y z : S,
      YangBaxter.map23 s (YangBaxter.map13 s (YangBaxter.map12 s (x, y, z))) =
        YangBaxter.map12 s (YangBaxter.map23 s (x, y, z)) :=
  ⟨fun h x y z ↦ congr_fun h (x, y, z), fun h ↦ funext fun ⟨x, y, z⟩ ↦ h x y z⟩

/-- The identity map on $S \times S$ is a set-theoretic pentagon solution. -/
theorem isSolution_id : IsSolution (id : S × S → S × S) :=
  (isSolution_iff_forall _).mpr fun _ _ _ ↦ rfl

/-- The first component binary operation $x \cdot y = (s(x, y))_1$ associated to a map
$s : S \times S \to S \times S$. -/
def mul (s : S × S → S × S) (x y : S) : S := (s (x, y)).1

lemma mul_def (s : S × S → S × S) (x : S) : mul s x = fun y ↦ (s (x, y)).1 := rfl

@[simp, grind =]
lemma mul_apply (s : S × S → S × S) (x y : S) : mul s x y = (s (x, y)).1 := rfl

/-- The second component map $\theta_x(y) = (s(x, y))_2$ associated to a map
$s : S \times S \to S \times S$. -/
def theta (s : S × S → S × S) (x y : S) : S := (s (x, y)).2

lemma theta_def (s : S × S → S × S) (x : S) : theta s x = fun y ↦ (s (x, y)).2 := rfl

@[simp, grind =]
lemma theta_apply (s : S × S → S × S) (x y : S) : theta s x y = (s (x, y)).2 := rfl

/-- Decomposition of $s(x, y)$ into `(mul s x y, theta s x y)`. -/
theorem pair_eq_mul_theta (s : S × S → S × S) (x y : S) :
    s (x, y) = (mul s x y, theta s x y) := rfl

/-- Equational characterization of `Pentagon.IsSolution` in terms of `Pentagon.mul` and
`Pentagon.theta`. -/
theorem isSolution_iff_equations (s : S × S → S × S) :
    IsSolution s ↔
      (∀ x y z : S, mul s (mul s x y) z = mul s x (mul s y z)) ∧
      (∀ x y z : S, mul s (theta s x y) (theta s (mul s x y) z) = theta s x (mul s y z)) ∧
      (∀ x y z : S, theta s (theta s x y) (theta s (mul s x y) z) = theta s y z) := by
  rw [isSolution_iff_forall]
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
    Prod.mk.injEq, ← mul_apply, ← theta_apply]
  exact ⟨fun h ↦ ⟨fun x y z ↦ (h x y z).1, fun x y z ↦ (h x y z).2.1, fun x y z ↦ (h x y z).2.2⟩,
    fun ⟨h1, h2, h3⟩ x y z ↦ ⟨h1 x y z, h2 x y z, h3 x y z⟩⟩

/-- The underlying semigroup `(S, mul s)` induced by a pentagon solution `hs : IsSolution s`. -/
@[instance_reducible]
def toSemigroup {s : S × S → S × S} (hs : IsSolution s) : Semigroup S where
  mul := mul s
  mul_assoc := ((isSolution_iff_equations s).mp hs).1

lemma toSemigroup_mul {s : S × S → S × S} (hs : IsSolution s) (x y : S) :
    let _ := toSemigroup hs
    x * y = mul s x y := rfl

/-- The order of a bijective map $s : S \times S \to S \times S$ viewed as a permutation in
`Equiv.Perm (S × S)` (`0` when $s$ has infinite order). -/
noncomputable def solOrder {s : S × S → S × S} (hb : Function.Bijective s) : ℕ :=
  orderOf (Equiv.ofBijective s hb)

lemma solOrder_def {s : S × S → S × S} (hb : Function.Bijective s) :
    solOrder hb = orderOf (Equiv.ofBijective s hb) := rfl

/-- Iterating a bijective map $s : S \times S \to S \times S$ by `Pentagon.solOrder hb` yields
the identity on $S \times S$. -/
theorem iterate_solOrder {s : S × S → S × S} (hb : Function.Bijective s) :
    s^[solOrder hb] = id := by
  funext p
  have hpow : (Equiv.ofBijective s hb ^ solOrder hb) p = p := by
    rw [solOrder_def, pow_orderOf_eq_one, Equiv.Perm.one_apply]
  have hcoe : (⇑(Equiv.ofBijective s hb) : S × S → S × S) = s := rfl
  rw [Equiv.Perm.coe_pow, hcoe] at hpow
  exact hpow

/-- Every bijective map on the square of a finite set has strictly positive finite order. -/
theorem solOrder_pos_of_finite [Finite S] {s : S × S → S × S} (hb : Function.Bijective s) :
    0 < solOrder hb :=
  orderOf_pos_iff.mpr (isOfFinOrder_of_finite (Equiv.ofBijective s hb))

/-- The order of an involutive map $s : S \times S \to S \times S$ divides $2$. -/
theorem solOrder_dvd_two_of_involutive {s : S × S → S × S} (hinv : Function.Involutive s) :
    solOrder hinv.bijective ∣ 2 := by
  refine orderOf_dvd_iff_pow_eq_one.mpr ?_
  ext p
  · exact congr_arg Prod.fst (hinv p)
  · exact congr_arg Prod.snd (hinv p)

end Core

/-! ### Section 2: Weak Commutativity, Non-Degeneracy, and Associated Permutation Group -/

section StructureDefs
variable {S : Type*}

/-- A semigroup $S$ is *weak commutative* if $x * y * z = x * z * y$ for all $x, y, z \in S$. -/
def IsWeakCommutative (S : Type*) [Semigroup S] : Prop :=
  ∀ x y z : S, x * y * z = x * z * y

lemma isWeakCommutative_def (S : Type*) [Semigroup S] :
    IsWeakCommutative S = ∀ x y z : S, x * y * z = x * z * y := rfl

@[simp, grind =]
lemma isWeakCommutative_iff (S : Type*) [Semigroup S] :
    IsWeakCommutative S ↔ ∀ x y z : S, x * y * z = x * z * y := Iff.rfl

/-- Every commutative semigroup is weak commutative. -/
theorem isWeakCommutative_of_commSemigroup (S : Type*) [CommSemigroup S] :
    IsWeakCommutative S :=
  fun x y z ↦ by rw [mul_assoc, mul_comm y z, mul_assoc]

/-- Every left-zero semigroup is weak commutative. -/
theorem isWeakCommutative_of_isLeftZeroSemigroup (S : Type*) [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) : IsWeakCommutative S :=
  fun x y z ↦ by simp only [Semigroup.isLeftZeroSemigroup_iff.mp hL]

/-- Equational characterization of `YangBaxter.IsCommutative` for arbitrary maps
$s : S \times S \to S \times S$: $s_{12} \circ s_{13} = s_{13} \circ s_{12}$ holds iff
$(x \cdot y) \cdot z = (x \cdot z) \cdot y$ and $\theta_{x \cdot y} = \theta_x$ for all
$x, y, z \in S$. -/
theorem isCommutative_iff_equations (s : S × S → S × S) :
    YangBaxter.IsCommutative s ↔
      (∀ x y z : S, mul s (mul s x y) z = mul s (mul s x z) y) ∧
        (∀ x y : S, theta s (mul s x y) = theta s x) := by
  rw [YangBaxter.isCommutative_iff]
  constructor
  · intro h
    have hpt : ∀ x y z : S,
        YangBaxter.map12 s (YangBaxter.map13 s (x, y, z)) =
          YangBaxter.map13 s (YangBaxter.map12 s (x, y, z)) := fun x y z ↦ congr_fun h (x, y, z)
    simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, Prod.mk.injEq,
      ← mul_apply, ← theta_apply] at hpt
    exact ⟨fun x y z ↦ (hpt x y z).1.symm, fun x y ↦ funext fun z ↦ (hpt x y z).2.2.symm⟩
  · rintro ⟨hm, ht⟩
    funext ⟨x, y, z⟩
    simp only [Function.comp_apply, YangBaxter.map12_apply, YangBaxter.map13_apply, Prod.mk.injEq,
      ← mul_apply, ← theta_apply]
    exact ⟨(hm x y z).symm, congr_fun (ht x z) y, (congr_fun (ht x y) z).symm⟩

/-- Characterization of `YangBaxter.IsCommutative` for a pentagon solution `hs : IsSolution s`:
$s$ is commutative iff its underlying semigroup `toSemigroup hs` is weak commutative and
$\theta_{x \cdot y} = \theta_x$ for all $x, y \in S$. -/
theorem isCommutative_iff_isWeakCommutative {s : S × S → S × S} (hs : IsSolution s) :
    YangBaxter.IsCommutative s ↔
      let _ := toSemigroup hs
      IsWeakCommutative S ∧ ∀ x y : S, theta s (mul s x y) = theta s x := by
  let _ := toSemigroup hs
  exact isCommutative_iff_equations s

/-- A map $s : S \times S \to S \times S$ is *non-degenerate* if $\theta_x = (s(x, \cdot))_2$ is
bijective for every $x \in S$. -/
def IsNondegenerate (s : S × S → S × S) : Prop :=
  ∀ x : S, Function.Bijective (theta s x)

lemma isNondegenerate_def (s : S × S → S × S) :
    IsNondegenerate s = ∀ x : S, Function.Bijective (theta s x) := rfl

@[simp, grind =]
lemma isNondegenerate_iff (s : S × S → S × S) :
    IsNondegenerate s ↔ ∀ x : S, Function.Bijective (theta s x) := Iff.rfl

/-- For a non-degenerate map $s$, the permutation $\theta_x \in \mathrm{Perm}(S)$ associated to
$x \in S$. -/
noncomputable def thetaPerm {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    Equiv.Perm S :=
  Equiv.ofBijective (theta s x) (hnd x)

lemma thetaPerm_def {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    thetaPerm hnd x = Equiv.ofBijective (theta s x) (hnd x) := rfl

@[simp, grind =]
lemma thetaPerm_coe {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    ⇑(thetaPerm hnd x) = theta s x := rfl

lemma thetaPerm_apply {s : S × S → S × S} (hnd : IsNondegenerate s) (x y : S) :
    thetaPerm hnd x y = theta s x y := rfl

@[grind =]
lemma thetaPerm_symm_apply {s : S × S → S × S} (hnd : IsNondegenerate s) (x y : S) :
    theta s x ((thetaPerm hnd x).symm y) = y :=
  (thetaPerm hnd x).apply_symm_apply y

@[grind =]
lemma thetaPerm_symm_apply_theta {s : S × S → S × S} (hnd : IsNondegenerate s) (x y : S) :
    (thetaPerm hnd x).symm (theta s x y) = y :=
  (thetaPerm hnd x).symm_apply_apply y

/-- The associated permutation group $\mathcal{G}(S, s) \le \mathrm{Perm}(S)$ generated by the
translations $\{\theta_x \mid x \in S\}$ for a non-degenerate map $s$. -/
noncomputable def assocPermGroup {s : S × S → S × S} (hnd : IsNondegenerate s) :
    Subgroup (Equiv.Perm S) :=
  Subgroup.closure (Set.range (thetaPerm hnd))

lemma assocPermGroup_def {s : S × S → S × S} (hnd : IsNondegenerate s) :
    assocPermGroup hnd = Subgroup.closure (Set.range (thetaPerm hnd)) := rfl

/-- Every generator `thetaPerm hnd x` belongs to `assocPermGroup hnd`. -/
theorem thetaPerm_mem_assocPermGroup {s : S × S → S × S} (hnd : IsNondegenerate s) (x : S) :
    thetaPerm hnd x ∈ assocPermGroup hnd :=
  Subgroup.subset_closure ⟨x, rfl⟩

end StructureDefs

/-! ### Section 3: Invariance under Solution Equivalences (`YangBaxter.SolEquiv`) -/

namespace SolEquiv
variable {S S' : Type*} {s : S × S → S × S} {s' : S' × S' → S' × S'}

/-- Compatibility of `Pentagon.mul` with a solution equivalence. -/
theorem map_mul (e : YangBaxter.SolEquiv s s') (x y : S) :
    mul s' (e x) (e y) = e (mul s x y) :=
  congr_arg Prod.fst (e.map_pair x y)

/-- Compatibility of `Pentagon.theta` with a solution equivalence. -/
theorem map_theta (e : YangBaxter.SolEquiv s s') (x y : S) :
    theta s' (e x) (e y) = e (theta s x y) :=
  congr_arg Prod.snd (e.map_pair x y)

private lemma map_map12 (e : YangBaxter.SolEquiv s s') (t : S × S × S) :
    YangBaxter.map12 s' (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (YangBaxter.map12 s t) := by
  rcases t with ⟨x, y, z⟩
  simp only [YangBaxter.map12_apply, Prod.map_apply, e.map_pair]

private lemma map_map13 (e : YangBaxter.SolEquiv s s') (t : S × S × S) :
    YangBaxter.map13 s' (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (YangBaxter.map13 s t) := by
  rcases t with ⟨x, y, z⟩
  simp only [YangBaxter.map13_apply, Prod.map_apply, e.map_pair]

private lemma map_map23 (e : YangBaxter.SolEquiv s s') (t : S × S × S) :
    YangBaxter.map23 s' (Prod.map e (Prod.map e e) t) =
      Prod.map e (Prod.map e e) (YangBaxter.map23 s t) := by
  rcases t with ⟨x, y, z⟩
  simp only [YangBaxter.map23_apply, Prod.map_apply, e.map_pair]

private lemma isSolution_mp (e : YangBaxter.SolEquiv s s') (hs : IsSolution s) :
    IsSolution s' := by
  refine (isSolution_iff_forall s').mpr fun x' y' z' ↦ ?_
  have hpre : (x', y', z') =
      Prod.map e (Prod.map e e) (YangBaxter.SolEquiv.symm e x',
        YangBaxter.SolEquiv.symm e y', YangBaxter.SolEquiv.symm e z') := by
    simp only [Prod.map_apply, YangBaxter.SolEquiv.apply_symm_apply]
  rw [hpre, map_map12, map_map13, map_map23, map_map23, map_map12,
    (isSolution_iff_forall s).mp hs]

/-- Invariance of `Pentagon.IsSolution` under `YangBaxter.SolEquiv`. -/
theorem isSolution_iff (e : YangBaxter.SolEquiv s s') : IsSolution s ↔ IsSolution s' :=
  ⟨isSolution_mp e, isSolution_mp (YangBaxter.SolEquiv.symm e)⟩

private lemma isCommutative_mp (e : YangBaxter.SolEquiv s s')
    (hc : YangBaxter.IsCommutative s) : YangBaxter.IsCommutative s' := by
  rw [YangBaxter.isCommutative_iff] at hc ⊢
  funext ⟨x', y', z'⟩
  have hpre : (x', y', z') =
      Prod.map e (Prod.map e e) (YangBaxter.SolEquiv.symm e x',
        YangBaxter.SolEquiv.symm e y', YangBaxter.SolEquiv.symm e z') := by
    simp only [Prod.map_apply, YangBaxter.SolEquiv.apply_symm_apply]
  simp only [Function.comp_apply]
  rw [hpre, map_map13, map_map12, map_map12, map_map13]
  exact congr_arg (Prod.map e (Prod.map e e)) (congr_fun hc _)

/-- Invariance of `YangBaxter.IsCommutative` under `YangBaxter.SolEquiv`. -/
theorem isCommutative_iff (e : YangBaxter.SolEquiv s s') :
    YangBaxter.IsCommutative s ↔ YangBaxter.IsCommutative s' :=
  ⟨isCommutative_mp e, isCommutative_mp (YangBaxter.SolEquiv.symm e)⟩

private lemma isNondegenerate_mp (e : YangBaxter.SolEquiv s s') (hnd : IsNondegenerate s) :
    IsNondegenerate s' := fun x' ↦ by
  have hconj : theta s' x' = e ∘ theta s (YangBaxter.SolEquiv.symm e x') ∘
      YangBaxter.SolEquiv.symm e := funext fun y' ↦ by
    simpa only [Function.comp_apply, YangBaxter.SolEquiv.apply_symm_apply] using
      map_theta e (YangBaxter.SolEquiv.symm e x') (YangBaxter.SolEquiv.symm e y')
  rw [hconj]
  exact e.bijective.comp ((hnd _).comp (YangBaxter.SolEquiv.symm e).bijective)

/-- Invariance of `Pentagon.IsNondegenerate` under `YangBaxter.SolEquiv`. -/
theorem isNondegenerate_iff (e : YangBaxter.SolEquiv s s') :
    IsNondegenerate s ↔ IsNondegenerate s' :=
  ⟨isNondegenerate_mp e, isNondegenerate_mp (YangBaxter.SolEquiv.symm e)⟩

/-- Solution equivalences preserve the order of bijective maps. -/
theorem solOrder_eq (e : YangBaxter.SolEquiv s s') (hb : Function.Bijective s)
    (hb' : Function.Bijective s') : solOrder hb = solOrder hb' := by
  let ep : S × S ≃ S' × S' := e.toEquiv.prodCongr e.toEquiv
  have hconj : ep.permCongrHom (Equiv.ofBijective s hb) = Equiv.ofBijective s' hb' := by
    ext ⟨x', y'⟩
    · have hm : e (mul s (e.toEquiv.symm x') (e.toEquiv.symm y')) = mul s' x' y' := by
        have h := (map_mul e (e.toEquiv.symm x') (e.toEquiv.symm y')).symm
        change e (mul s (e.toEquiv.symm x') (e.toEquiv.symm y')) =
          mul s' (e.toEquiv (e.toEquiv.symm x')) (e.toEquiv (e.toEquiv.symm y')) at h
        rwa [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
      simpa only [ep, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.prodCongr_apply,
        Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.coe_ofBijective,
        YangBaxter.SolEquiv.coe_toEquiv, Prod.map_fst, Prod.map_snd, ← mul_apply] using hm
    · have ht : e (theta s (e.toEquiv.symm x') (e.toEquiv.symm y')) = theta s' x' y' := by
        have h := (map_theta e (e.toEquiv.symm x') (e.toEquiv.symm y')).symm
        change e (theta s (e.toEquiv.symm x') (e.toEquiv.symm y')) =
          theta s' (e.toEquiv (e.toEquiv.symm x')) (e.toEquiv (e.toEquiv.symm y')) at h
        rwa [e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply] at h
      simpa only [ep, Equiv.permCongrHom_coe, Equiv.permCongr_apply, Equiv.prodCongr_apply,
        Equiv.prodCongr_symm, Equiv.symm_symm, Equiv.coe_ofBijective,
        YangBaxter.SolEquiv.coe_toEquiv, Prod.map_fst, Prod.map_snd, ← theta_apply] using ht
  rw [solOrder_def, solOrder_def, ← hconj, MulEquiv.orderOf_eq]

/-- Semigroup isomorphism `(S, mul s) ≃* (S', mul s')` induced by a `YangBaxter.SolEquiv`. -/
def toSemigroupMulEquiv (hs : IsSolution s) (hs' : IsSolution s')
    (e : YangBaxter.SolEquiv s s') :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    S ≃* S' :=
  let _ := toSemigroup hs
  let _ := toSemigroup hs'
  { toEquiv := e.toEquiv
    map_mul' := fun x y ↦ (map_mul e x y).symm }

lemma toSemigroupMulEquiv_apply (hs : IsSolution s) (hs' : IsSolution s')
    (e : YangBaxter.SolEquiv s s') (x : S) :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    toSemigroupMulEquiv hs hs' e x = e x := rfl

lemma toSemigroupMulEquiv_symm_apply (hs : IsSolution s) (hs' : IsSolution s')
    (e : YangBaxter.SolEquiv s s') (x' : S') :
    let _ := toSemigroup hs
    let _ := toSemigroup hs'
    (toSemigroupMulEquiv hs hs' e).symm x' = YangBaxter.SolEquiv.symm e x' := rfl

/-- Conjugation isomorphism `assocPermGroup hnd ≃* assocPermGroup hnd'` induced by a
`YangBaxter.SolEquiv`. -/
noncomputable def assocPermGroupMulEquiv (hnd : IsNondegenerate s) (hnd' : IsNondegenerate s')
    (e : YangBaxter.SolEquiv s s') :
    assocPermGroup hnd ≃* assocPermGroup hnd' := by
  have hgen : ∀ x : S, e.toEquiv.permCongrHom (thetaPerm hnd x) = thetaPerm hnd' (e x) := by
    intro x
    ext y'
    have ht : e (theta s x (e.toEquiv.symm y')) = theta s' (e x) y' := by
      have h := (map_theta e x (e.toEquiv.symm y')).symm
      change e (theta s x (e.toEquiv.symm y')) =
        theta s' (e x) (e.toEquiv (e.toEquiv.symm y')) at h
      rwa [e.toEquiv.apply_symm_apply] at h
    simpa only [Equiv.permCongrHom_coe, Equiv.permCongr_apply, thetaPerm_coe,
      YangBaxter.SolEquiv.coe_toEquiv] using ht
  have hmap : (assocPermGroup hnd).map (e.toEquiv.permCongrHom : Equiv.Perm S →* Equiv.Perm S') =
      assocPermGroup hnd' := by
    rw [assocPermGroup_def, assocPermGroup_def, MonoidHom.map_closure]
    congr 1
    ext p'
    simp only [Set.mem_image, Set.mem_range, MonoidHom.coe_ofClass]
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, (hgen x).symm⟩
    · rintro ⟨x', rfl⟩
      refine ⟨thetaPerm hnd (YangBaxter.SolEquiv.symm e x'),
        ⟨YangBaxter.SolEquiv.symm e x', rfl⟩, ?_⟩
      have hx := hgen (YangBaxter.SolEquiv.symm e x')
      rwa [YangBaxter.SolEquiv.apply_symm_apply] at hx
  exact (e.toEquiv.permCongrHom.subgroupMap (assocPermGroup hnd)).trans
    (MulEquiv.subgroupCongr hmap)

@[simp, grind =]
lemma assocPermGroupMulEquiv_coe_apply (hnd : IsNondegenerate s) (hnd' : IsNondegenerate s')
    (e : YangBaxter.SolEquiv s s') (g : assocPermGroup hnd) :
    ((assocPermGroupMulEquiv hnd hnd' e g : assocPermGroup hnd') : Equiv.Perm S') =
      e.toEquiv.permCongr (g : Equiv.Perm S) := rfl

end SolEquiv

/-! ### Section 4: Subsolutions and Subsemigroup Characterization -/

section Subsolution
variable {S : Type*}

/-- A subset $T \subseteq S$ is a *subsolution* of $(S, s)$ if $T$ is closed under both
`Pentagon.mul s` and `Pentagon.theta s`. -/
def IsSubsolution (s : S × S → S × S) (T : Set S) : Prop :=
  ∀ x ∈ T, ∀ y ∈ T, mul s x y ∈ T ∧ theta s x y ∈ T

lemma isSubsolution_def (s : S × S → S × S) (T : Set S) :
    IsSubsolution s T = ∀ x ∈ T, ∀ y ∈ T, mul s x y ∈ T ∧ theta s x y ∈ T := rfl

@[simp, grind =]
lemma isSubsolution_iff (s : S × S → S × S) (T : Set S) :
    IsSubsolution s T ↔ ∀ x ∈ T, ∀ y ∈ T, mul s x y ∈ T ∧ theta s x y ∈ T := Iff.rfl

/-- The empty subset is always a subsolution. -/
theorem isSubsolution_empty (s : S × S → S × S) : IsSubsolution s ∅ :=
  fun _ hx ↦ False.elim hx

/-- The whole set `Set.univ` is always a subsolution. -/
theorem isSubsolution_univ (s : S × S → S × S) : IsSubsolution s Set.univ :=
  fun _ _ _ _ ↦ ⟨trivial, trivial⟩

/-- The intersection of two subsolutions is a subsolution. -/
theorem IsSubsolution.inter {s : S × S → S × S} {T₁ T₂ : Set S}
    (h₁ : IsSubsolution s T₁) (h₂ : IsSubsolution s T₂) : IsSubsolution s (T₁ ∩ T₂) :=
  fun x ⟨hx₁, hx₂⟩ y ⟨hy₁, hy₂⟩ ↦
    ⟨⟨(h₁ x hx₁ y hy₁).1, (h₂ x hx₂ y hy₂).1⟩, ⟨(h₁ x hx₁ y hy₁).2, (h₂ x hx₂ y hy₂).2⟩⟩

/-- The restriction $s|_{T \times T} : ↥T \times ↥T \to ↥T \times ↥T$ associated to a subsolution
`hT : IsSubsolution s T`. -/
def IsSubsolution.restrictMap {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    ↥T × ↥T → ↥T × ↥T :=
  fun p ↦ (⟨mul s p.1.1 p.2.1, (hT p.1.1 p.1.2 p.2.1 p.2.2).1⟩,
           ⟨theta s p.1.1 p.2.1, (hT p.1.1 p.1.2 p.2.1 p.2.2).2⟩)

lemma IsSubsolution.restrictMap_def {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    hT.restrictMap = fun p : ↥T × ↥T ↦
      (⟨mul s p.1.1 p.2.1, (hT p.1.1 p.1.2 p.2.1 p.2.2).1⟩,
       ⟨theta s p.1.1 p.2.1, (hT p.1.1 p.1.2 p.2.1 p.2.2).2⟩) := rfl

@[simp, grind =]
lemma IsSubsolution.restrictMap_apply {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T)
    (x y : ↥T) :
    hT.restrictMap (x, y) =
      (⟨mul s x.1 y.1, (hT x.1 x.2 y.1 y.2).1⟩,
       ⟨theta s x.1 y.1, (hT x.1 x.2 y.1 y.2).2⟩) := rfl

/-- The inclusion `Subtype.val : ↥T → S` of a subsolution is a `YangBaxter.IsSolHom`. -/
theorem IsSubsolution.isSolHom_val {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    YangBaxter.IsSolHom hT.restrictMap s Subtype.val :=
  fun _ _ ↦ rfl

/-- Characterization of when the restricted map `hT.restrictMap` satisfies the pentagon equation
on `↥T`: iff the pointwise pentagon identity for `s` holds on all triples in `T`. -/
theorem isSolution_restrictMap_iff {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T) :
    IsSolution hT.restrictMap ↔
      ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T,
        YangBaxter.map23 s (YangBaxter.map13 s (YangBaxter.map12 s (x, y, z))) =
          YangBaxter.map12 s (YangBaxter.map23 s (x, y, z)) := by
  rw [isSolution_iff_forall]
  constructor
  · intro h x hx y hy z hz
    have hpt := h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    simpa only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
      IsSubsolution.restrictMap_apply, Prod.mk.injEq, Subtype.mk.injEq, ← mul_apply,
      ← theta_apply] using hpt
  · intro h ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩
    have hpt := h x hx y hy z hz
    simpa only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply,
      IsSubsolution.restrictMap_apply, Prod.mk.injEq, Subtype.mk.injEq, ← mul_apply,
      ← theta_apply] using hpt

/-- Restriction of a pentagon solution to any subsolution is a pentagon solution. -/
theorem IsSubsolution.isSolution_restrictMap {s : S × S → S × S} {T : Set S}
    (hT : IsSubsolution s T) (hs : IsSolution s) : IsSolution hT.restrictMap :=
  (isSolution_restrictMap_iff hT).mpr fun x _ y _ z _ ↦ (isSolution_iff_forall s).mp hs x y z

/-- Restriction of a commutative map to a subsolution is commutative. -/
theorem IsSubsolution.isCommutative {s : S × S → S × S} {T : Set S} (hT : IsSubsolution s T)
    (hc : YangBaxter.IsCommutative s) : YangBaxter.IsCommutative hT.restrictMap := by
  rw [YangBaxter.isCommutative_iff] at hc ⊢
  funext ⟨x, y, z⟩
  have hpt := congr_fun hc (x.1, y.1, z.1)
  simpa only [Function.comp_apply, YangBaxter.map12_apply, YangBaxter.map13_apply,
    IsSubsolution.restrictMap_apply, Prod.mk.injEq, Subtype.mk.injEq, ← mul_apply,
    ← theta_apply] using hpt

/-- A subset $T \subseteq S$ is a subsolution of a pentagon solution `hs : IsSolution s` iff $T$ is
a subsemigroup of `toSemigroup hs` closed under `theta s x` for all $x \in T$. -/
theorem isSubsolution_iff_subsemigroup_and_theta {s : S × S → S × S} (hs : IsSolution s)
    (T : Set S) :
    let _ := toSemigroup hs
    IsSubsolution s T ↔
      (∃ U : Subsemigroup S, (U : Set S) = T) ∧ ∀ x ∈ T, ∀ y ∈ T, theta s x y ∈ T := by
  let _ := toSemigroup hs
  constructor
  · intro hT
    refine ⟨⟨⟨T, fun hx hy ↦ (hT _ hx _ hy).1⟩, rfl⟩, fun x hx y hy ↦ (hT x hx y hy).2⟩
  · rintro ⟨⟨U, rfl⟩, ht⟩ x hx y hy
    exact ⟨U.mul_mem hx hy, ht x hx y hy⟩

end Subsolution

/-! ### Section 5: Involutive Solutions and Left-Zero Semigroups -/

section InvolutiveAndLeftZero
variable {S : Type*}

/-- Every involutive solution of the pentagon equation is commutative. -/
theorem isCommutative_of_involutive {s : S × S → S × S} (hs : IsSolution s)
    (hinv : Function.Involutive s) : YangBaxter.IsCommutative s := by
  let A := YangBaxter.map12 s
  let B := YangBaxter.map13 s
  let C := YangBaxter.map23 s
  have hA : A ∘ A = id := funext fun ⟨x, y, z⟩ ↦ by
    simp only [A, Function.comp_apply, YangBaxter.map12_apply, hinv (x, y), id_eq]
  have hB : B ∘ B = id := funext fun ⟨x, y, z⟩ ↦ by
    simp only [B, Function.comp_apply, YangBaxter.map13_apply, hinv (x, z), id_eq]
  have hC : C ∘ C = id := funext fun ⟨x, y, z⟩ ↦ by
    simp only [C, Function.comp_apply, YangBaxter.map23_apply, hinv (y, z), id_eq]
  have hpent : C ∘ B ∘ A = A ∘ C := (isSolution_iff s).mp hs
  have hBA : B ∘ A = C ∘ A ∘ C := calc
    B ∘ A = (C ∘ C) ∘ (B ∘ A) := by rw [hC, Function.id_comp]
    _ = C ∘ (C ∘ B ∘ A) := by simp only [Function.comp_assoc]
    _ = C ∘ A ∘ C := by rw [hpent]
  have hABC_AC : (A ∘ B ∘ C) ∘ (A ∘ C) = id := calc
    (A ∘ B ∘ C) ∘ (A ∘ C) = (A ∘ B ∘ C) ∘ (C ∘ B ∘ A) := by rw [hpent]
    _ = A ∘ (B ∘ ((C ∘ C) ∘ (B ∘ A))) := by simp only [Function.comp_assoc]
    _ = A ∘ ((B ∘ B) ∘ A) := by rw [hC, Function.id_comp, Function.comp_assoc]
    _ = A ∘ A := by rw [hB, Function.id_comp]
    _ = id := hA
  have hABC : A ∘ B ∘ C = C ∘ A := calc
    A ∘ B ∘ C = (A ∘ B ∘ C) ∘ (A ∘ (C ∘ C) ∘ A) := by
          rw [hC, Function.id_comp, hA, Function.comp_id]
    _ = ((A ∘ B ∘ C) ∘ (A ∘ C)) ∘ (C ∘ A) := by simp only [Function.comp_assoc]
    _ = C ∘ A := by rw [hABC_AC, Function.id_comp]
  have hAB : A ∘ B = C ∘ A ∘ C := calc
    A ∘ B = (A ∘ B) ∘ (C ∘ C) := by rw [hC, Function.comp_id]
    _ = (A ∘ B ∘ C) ∘ C := by simp only [Function.comp_assoc]
    _ = C ∘ A ∘ C := by rw [hABC, Function.comp_assoc]
  rw [YangBaxter.isCommutative_iff]
  exact hAB.trans hBA.symm

/-- Every involutive solution of the pentagon equation is non-degenerate. -/
theorem isNondegenerate_of_involutive {s : S × S → S × S} (hs : IsSolution s)
    (hinv : Function.Involutive s) : IsNondegenerate s := by
  have htheta := ((isCommutative_iff_equations s).mp (isCommutative_of_involutive hs hinv)).2
  refine fun x ↦ Function.Involutive.bijective fun y ↦ ?_
  have hsnd := congr_arg Prod.snd (hinv (x, y))
  simp only [← mul_apply, ← theta_apply] at hsnd
  rwa [htheta x y] at hsnd

/-- Every map $s : S \times S \to S \times S$ satisfying `mul s x y = x` for all $x, y \in S$ is
commutative. -/
theorem isCommutative_of_mul_eq_fst {s : S × S → S × S} (hmul : ∀ x y : S, mul s x y = x) :
    YangBaxter.IsCommutative s :=
  (isCommutative_iff_equations s).mpr
    ⟨fun _ _ _ ↦ by simp only [hmul], fun x y ↦ by rw [hmul x y]⟩

/-- Every map (in particular, every pentagon solution) on a left-zero semigroup with `mul s x y =
x * y` is commutative. -/
theorem isCommutative_of_isLeftZeroSemigroup [Semigroup S]
    (hL : Semigroup.IsLeftZeroSemigroup S) {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x * y) : YangBaxter.IsCommutative s :=
  isCommutative_of_mul_eq_fst fun x y ↦
    (hmul x y).trans (Semigroup.isLeftZeroSemigroup_iff.mp hL x y)

/-- For a map $s : S \times S \to S \times S$ with `mul s x y = x` for all $x, y \in S$,
bijectivity of `s` is equivalent to `Pentagon.IsNondegenerate s`. -/
theorem bijective_iff_isNondegenerate_of_mul_eq_fst {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x) :
    Function.Bijective s ↔ IsNondegenerate s := by
  constructor
  · rintro ⟨hinj, hsurj⟩ x
    refine ⟨fun y₁ y₂ hy ↦ ?_, fun z ↦ ?_⟩
    · have hpair : s (x, y₁) = s (x, y₂) :=
        Prod.ext ((hmul x y₁).trans (hmul x y₂).symm) hy
      exact congr_arg Prod.snd (hinj hpair)
    · obtain ⟨⟨a, b⟩, hab⟩ := hsurj (x, z)
      have ha : a = x := (hmul a b).symm.trans (congr_arg Prod.fst hab)
      subst ha
      exact ⟨b, congr_arg Prod.snd hab⟩
  · intro hnd
    refine ⟨fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h ↦ ?_, fun ⟨x, z⟩ ↦ ?_⟩
    · have hx : x₁ = x₂ := (hmul x₁ y₁).symm.trans ((congr_arg Prod.fst h).trans (hmul x₂ y₂))
      subst hx
      exact Prod.ext rfl ((hnd x₁).1 (congr_arg Prod.snd h))
    · obtain ⟨y, hy⟩ := (hnd x).2 z
      exact ⟨(x, y), Prod.ext (hmul x y) hy⟩

/-- Every union of `assocPermGroup hnd`-orbits (i.e. `assocPermGroup hnd`-invariant subset) is a
subsolution when `mul s x y = x` for all $x, y \in S$. -/
theorem isSubsolution_of_invariant_of_mul_eq_fst {s : S × S → S × S}
    (hmul : ∀ x y : S, mul s x y = x) (hnd : IsNondegenerate s) (T : Set S)
    (hT : ∀ g ∈ assocPermGroup hnd, ∀ x ∈ T, g x ∈ T) : IsSubsolution s T :=
  fun x hx y hy ↦
    ⟨(hmul x y).symm ▸ hx,
     hT (thetaPerm hnd x) (thetaPerm_mem_assocPermGroup hnd x) y hy⟩

end InvolutiveAndLeftZero

/-! ### Section 6: Standard Constructions (`idemEndMap`, `elemAbelianTwoMap`, `commIdemMap`) -/

section Examples
variable {S : Type*}

/-- Map $(x, y) \mapsto (x * y, f(y))$ built from a semigroup $S$ and an endomorphism
$f : S \to_{\mathrm{n}*} S$. -/
def idemEndMap [Semigroup S] (f : S →ₙ* S) : S × S → S × S :=
  fun p ↦ (p.1 * p.2, f p.2)

lemma idemEndMap_def [Semigroup S] (f : S →ₙ* S) :
    idemEndMap f = fun p ↦ (p.1 * p.2, f p.2) := rfl

@[simp, grind =]
lemma idemEndMap_apply [Semigroup S] (f : S →ₙ* S) (x y : S) :
    idemEndMap f (x, y) = (x * y, f y) := rfl

/-- Characterization of when `Pentagon.idemEndMap f` satisfies the pentagon equation: iff $f$ is
idempotent (`f ∘ f = f`). -/
theorem isSolution_idemEndMap_iff [Semigroup S] (f : S →ₙ* S) :
    IsSolution (idemEndMap f) ↔ f ∘ f = f := by
  rw [isSolution_iff_equations]
  simp only [mul_apply, theta_apply, idemEndMap_apply, map_mul, implies_true, true_and]
  constructor
  · intro ⟨_, h3⟩
    exact funext fun z ↦ h3 z z z
  · intro hf
    exact ⟨fun x y z ↦ mul_assoc x y z, fun _ _ z ↦ congr_fun hf z⟩

/-- For an idempotent semigroup endomorphism `f` (`f ∘ f = f`), `Pentagon.idemEndMap f` is a
pentagon solution. -/
theorem isSolution_idemEndMap [Semigroup S] (f : S →ₙ* S) (hf : f ∘ f = f) :
    IsSolution (idemEndMap f) :=
  (isSolution_idemEndMap_iff f).mpr hf

/-- Map $(x, y) \mapsto (x, x + y)$ on an additive structure $S$. -/
def elemAbelianTwoMap [Add S] : S × S → S × S :=
  fun p ↦ (p.1, p.1 + p.2)

lemma elemAbelianTwoMap_def [Add S] :
    elemAbelianTwoMap (S := S) = fun p ↦ (p.1, p.1 + p.2) := rfl

@[simp, grind =]
lemma elemAbelianTwoMap_apply [Add S] (x y : S) :
    elemAbelianTwoMap (x, y) = (x, x + y) := rfl

/-- For any `[Add S]`, `Pentagon.elemAbelianTwoMap` is commutative. -/
theorem isCommutative_elemAbelianTwoMap [Add S] :
    YangBaxter.IsCommutative (elemAbelianTwoMap (S := S)) :=
  isCommutative_of_mul_eq_fst fun _ _ ↦ rfl

/-- For any `[AddGroup S]`, `Pentagon.elemAbelianTwoMap` is non-degenerate. -/
theorem isNondegenerate_elemAbelianTwoMap [AddGroup S] :
    IsNondegenerate (elemAbelianTwoMap (S := S)) :=
  fun x ↦ (Equiv.addLeft x).bijective

/-- `Pentagon.elemAbelianTwoMap` is involutive whenever every element satisfies $x + x = 0$. -/
theorem involutive_elemAbelianTwoMap [AddGroup S] (h2 : ∀ x : S, x + x = 0) :
    Function.Involutive (elemAbelianTwoMap (S := S)) := fun ⟨x, y⟩ ↦ by
  simp only [elemAbelianTwoMap_apply, ← add_assoc, h2 x, zero_add]

/-- `Pentagon.elemAbelianTwoMap` satisfies the pentagon equation iff $x + x = 0$ for all
$x \in S$. -/
theorem isSolution_elemAbelianTwoMap_iff [AddGroup S] :
    IsSolution (elemAbelianTwoMap (S := S)) ↔ ∀ x : S, x + x = 0 := by
  rw [isSolution_iff_equations]
  simp only [mul_apply, theta_apply, elemAbelianTwoMap_apply, implies_true, true_and]
  constructor
  · intro h3 x
    simpa only [add_zero, zero_add] using h3 x 0 0
  · intro h2
    have hneg : ∀ a : S, -a = a := fun a ↦ neg_eq_of_add_eq_zero_left (h2 a)
    have hcomm : ∀ a b : S, a + b = b + a := fun a b ↦ by
      rw [← hneg (a + b), neg_add_rev, hneg a, hneg b]
    intro x y z
    rw [hcomm x y, add_assoc, ← add_assoc x x z, h2 x, zero_add]

/-- When $x + x = 0$ for all $x \in S$, `Pentagon.elemAbelianTwoMap` is a pentagon solution. -/
theorem isSolution_elemAbelianTwoMap [AddGroup S] (h2 : ∀ x : S, x + x = 0) :
    IsSolution (elemAbelianTwoMap (S := S)) :=
  isSolution_elemAbelianTwoMap_iff.mpr h2

/-- Explicit group isomorphism `Multiplicative S ≃* assocPermGroup hnd` for
`Pentagon.elemAbelianTwoMap` on any `[AddGroup S]`. -/
noncomputable def assocPermGroupElemAbelianTwoMapMulEquiv [AddGroup S] :
    Multiplicative S ≃* assocPermGroup (isNondegenerate_elemAbelianTwoMap (S := S)) := by
  let hnd := isNondegenerate_elemAbelianTwoMap (S := S)
  have hadd : ∀ a b : S, thetaPerm hnd (a + b) = thetaPerm hnd a * thetaPerm hnd b := fun a b ↦
    Equiv.ext fun y ↦ add_assoc a b y
  have hform : ∀ g ∈ assocPermGroup hnd, ∀ y : S, g y = g 0 + y := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem p hp =>
      rcases hp with ⟨x, rfl⟩
      intro y
      simp only [thetaPerm_coe, theta_apply, elemAbelianTwoMap_apply, add_zero]
    | one =>
      intro y
      simp only [Equiv.Perm.one_apply, zero_add]
    | mul f g _ _ ihf ihg =>
      intro y
      rw [Equiv.Perm.mul_apply, ihg y, ihf (g 0 + y), ← add_assoc, ← ihf (g 0),
        ← Equiv.Perm.mul_apply]
    | inv f _ ihf =>
      intro y
      have hfinv : ∀ z : S, f (f⁻¹ z) = z := fun z ↦ by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      have h0 : 0 = f 0 + f⁻¹ 0 := (hfinv 0).symm.trans (ihf (f⁻¹ 0))
      have hy : y = f 0 + f⁻¹ y := (hfinv y).symm.trans (ihf (f⁻¹ y))
      have hinv0 : f⁻¹ 0 = -(f 0) := eq_neg_of_add_eq_zero_right h0.symm
      rw [hinv0]
      exact eq_neg_add_of_add_eq hy.symm
  refine ⟨⟨fun x ↦ ⟨thetaPerm hnd (Multiplicative.toAdd x), thetaPerm_mem_assocPermGroup hnd _⟩,
    fun g ↦ Multiplicative.ofAdd (g.1 0), fun x ↦ ?_, fun g ↦ ?_⟩, fun x y ↦ ?_⟩
  · change Multiplicative.ofAdd (thetaPerm hnd (Multiplicative.toAdd x) 0) = x
    simp only [thetaPerm_coe, theta_apply, elemAbelianTwoMap_apply, add_zero]
    rfl
  · refine Subtype.ext (Equiv.ext fun y ↦ ?_)
    change thetaPerm hnd (g.1 0) y = g.1 y
    simpa only [thetaPerm_coe, theta_apply, elemAbelianTwoMap_apply] using (hform g.1 g.2 y).symm
  · exact Subtype.ext (by simp only [toAdd_mul, hadd]; rfl)

/-- Map $(x, y) \mapsto (f(x), g(y))$ built from two maps $f, g : S \to S$. -/
def commIdemMap (f g : S → S) : S × S → S × S :=
  fun p ↦ (f p.1, g p.2)

lemma commIdemMap_def (f g : S → S) :
    commIdemMap f g = fun p ↦ (f p.1, g p.2) := rfl

@[simp, grind =]
lemma commIdemMap_apply (f g : S → S) (x y : S) :
    commIdemMap f g (x, y) = (f x, g y) := rfl

/-- `Pentagon.commIdemMap f g` is always commutative. -/
theorem isCommutative_commIdemMap (f g : S → S) :
    YangBaxter.IsCommutative (commIdemMap f g) :=
  (isCommutative_iff_equations _).mpr ⟨fun _ _ _ ↦ rfl, fun _ _ ↦ rfl⟩

/-- `Pentagon.commIdemMap f g` satisfies the pentagon equation iff $f$ and $g$ are commuting
idempotent maps. -/
theorem isSolution_commIdemMap_iff (f g : S → S) :
    IsSolution (commIdemMap f g) ↔ f ∘ f = f ∧ g ∘ g = g ∧ f ∘ g = g ∘ f := by
  rw [isSolution_iff_equations]
  simp only [mul_apply, theta_apply, commIdemMap_apply]
  constructor
  · intro ⟨h1, h2, h3⟩
    exact ⟨funext fun x ↦ h1 x x x, funext fun z ↦ h3 z z z, funext fun y ↦ h2 y y y⟩
  · rintro ⟨hf, hg, hfg⟩
    exact ⟨fun x _ _ ↦ congr_fun hf x, fun _ y _ ↦ congr_fun hfg y, fun _ _ z ↦ congr_fun hg z⟩

/-- When `f` and `g` are commuting idempotent maps, `Pentagon.commIdemMap f g` is a pentagon
solution. -/
theorem isSolution_commIdemMap (f g : S → S) (hf : f ∘ f = f) (hg : g ∘ g = g)
    (hfg : f ∘ g = g ∘ f) : IsSolution (commIdemMap f g) :=
  (isSolution_commIdemMap_iff f g).mpr ⟨hf, hg, hfg⟩

end Examples

/-! ### Section 7: Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Positive witness for `Pentagon.IsSolution` on a nontrivial carrier (`ZMod 2` with
`elemAbelianTwoMap`). -/
theorem exists_nontrivial_isSolution :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s :=
  ⟨ZMod 2, elemAbelianTwoMap, inferInstance,
    isSolution_elemAbelianTwoMap fun x ↦ by fin_cases x <;> rfl⟩

/-- Negative witness for `Pentagon.IsSolution` on a nontrivial carrier (`Bool` via a
non-idempotent `commIdemMap`). -/
theorem exists_nontrivial_not_isSolution :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ ¬ IsSolution s := by
  refine ⟨Bool, commIdemMap Bool.not id, inferInstance, fun h ↦ ?_⟩
  have h1 := ((isSolution_commIdemMap_iff Bool.not id).mp h).1
  exact Bool.noConfusion (congr_fun h1 true)

/-- Positive witness for `YangBaxter.IsCommutative` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_isCommutative :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s ∧ YangBaxter.IsCommutative s :=
  ⟨ZMod 2, elemAbelianTwoMap, inferInstance,
    isSolution_elemAbelianTwoMap fun x ↦ by fin_cases x <;> rfl,
    isCommutative_elemAbelianTwoMap⟩

/-- Negative witness for `YangBaxter.IsCommutative` on a nontrivial pentagon solution
(`Semigroup.RightZeroSemigroup Bool` with `idemEndMap`). -/
theorem exists_nontrivial_not_isCommutative :
    ∃ (S : Type) (s : S × S → S × S),
      Nontrivial S ∧ IsSolution s ∧ ¬ YangBaxter.IsCommutative s := by
  refine ⟨Semigroup.RightZeroSemigroup Bool, idemEndMap (MulHom.id _), inferInstance,
    isSolution_idemEndMap _ rfl, fun hc ↦ ?_⟩
  have hm := ((isCommutative_iff_equations _).mp hc).1 ⟨true⟩ ⟨true⟩ ⟨false⟩
  simp only [mul_apply, idemEndMap_apply, Semigroup.RightZeroSemigroup.mul_eq] at hm
  exact Bool.noConfusion (congr_arg Semigroup.RightZeroSemigroup.val hm)

/-- Positive witness for `Pentagon.IsNondegenerate` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_isNondegenerate :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s ∧ IsNondegenerate s :=
  ⟨ZMod 2, elemAbelianTwoMap, inferInstance,
    isSolution_elemAbelianTwoMap fun x ↦ by fin_cases x <;> rfl,
    isNondegenerate_elemAbelianTwoMap⟩

/-- Negative witness for `Pentagon.IsNondegenerate` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_not_isNondegenerate :
    ∃ (S : Type) (s : S × S → S × S), Nontrivial S ∧ IsSolution s ∧ ¬ IsNondegenerate s := by
  refine ⟨Bool, commIdemMap id (fun _ ↦ false), inferInstance,
    isSolution_commIdemMap _ _ rfl rfl rfl, fun hnd ↦ ?_⟩
  exact Bool.noConfusion (@(hnd false).1 true false rfl)

/-- Positive witness for `Pentagon.IsWeakCommutative` on a nontrivial non-commutative semigroup
(`Semigroup.LeftZeroSemigroup Bool`). -/
theorem exists_nontrivial_isWeakCommutative :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ IsWeakCommutative S :=
  ⟨Semigroup.LeftZeroSemigroup Bool, inferInstance, inferInstance,
    isWeakCommutative_of_isLeftZeroSemigroup _ (Semigroup.LeftZeroSemigroup.isLeftZeroSemigroup _)⟩

/-- Negative witness for `Pentagon.IsWeakCommutative` on a nontrivial semigroup
(`Semigroup.RightZeroSemigroup Bool`). -/
theorem exists_nontrivial_not_isWeakCommutative :
    ∃ (S : Type) (_ : Semigroup S), Nontrivial S ∧ ¬ IsWeakCommutative S := by
  refine ⟨Semigroup.RightZeroSemigroup Bool, inferInstance, inferInstance, fun hw ↦ ?_⟩
  have h1 := hw ⟨true⟩ ⟨true⟩ ⟨false⟩
  simp only [Semigroup.RightZeroSemigroup.mul_eq] at h1
  exact Bool.noConfusion (congr_arg Semigroup.RightZeroSemigroup.val h1)

/-- Positive witness for `Pentagon.IsSubsolution` on a nontrivial proper nonempty subset. -/
theorem exists_nontrivial_isSubsolution :
    ∃ (S : Type) (s : S × S → S × S) (T : Set S),
      Nontrivial S ∧ T.Nonempty ∧ T ≠ Set.univ ∧ IsSolution s ∧ IsSubsolution s T := by
  let s : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) → (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    elemAbelianTwoMap
  let T : Set (ZMod 2 × ZMod 2) := {p | p.2 = 0}
  have hs : IsSolution s := isSolution_elemAbelianTwoMap fun x ↦ by
    rcases x with ⟨a, b⟩
    ext <;> fin_cases a <;> fin_cases b <;> rfl
  refine ⟨ZMod 2 × ZMod 2, s, T, inferInstance, ⟨(0, 0), rfl⟩, fun h ↦ ?_, hs, ?_⟩
  · have hmem : ((0 : ZMod 2), (1 : ZMod 2)) ∈ T := h.symm ▸ Set.mem_univ _
    exact one_ne_zero hmem
  · intro x hx y hy
    refine ⟨hx, ?_⟩
    change (x + y).2 = 0
    simp only [Prod.snd_add] at hx hy ⊢
    rw [hx, hy, add_zero]

/-- Negative witness for `Pentagon.IsSubsolution` on a nontrivial pentagon solution. -/
theorem exists_nontrivial_not_isSubsolution :
    ∃ (S : Type) (s : S × S → S × S) (T : Set S),
      Nontrivial S ∧ IsSolution s ∧ ¬ IsSubsolution s T := by
  let s : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 := elemAbelianTwoMap
  refine ⟨ZMod 2, s, ({(1 : ZMod 2)} : Set (ZMod 2)), inferInstance,
    isSolution_elemAbelianTwoMap fun x ↦ by fin_cases x <;> rfl, fun hT ↦ ?_⟩
  have h2 := (hT 1 rfl 1 rfl).2
  simp only [s, theta_apply, elemAbelianTwoMap_apply, Set.mem_singleton_iff] at h2
  revert h2
  decide

end Witnesses

end Pentagon
