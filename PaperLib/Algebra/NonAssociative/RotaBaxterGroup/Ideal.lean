module

public import PaperLib.Algebra.NonAssociative.RotaBaxterGroup.Basic

import Mathlib.Tactic.Group

/-!
# Subgroups, Ideals, Centers, Quotients, and Isomorphisms of Relative Rota--Baxter Groups

This module develops the substructure and quotient theory of relative Rota--Baxter groups
$(H, G, \phi, R)$ unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Subgroup R`: a pair $(K, L)$ with $K \le H$, $L \le G$,
  $\phi_\ell(K) \subseteq K$ for all $\ell \in L$, and $R(K) \subseteq L$, inheriting a
  canonical `PaperLib.RotaBaxter.RelRotaBaxterGroup K L` structure.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Ideal R`: a relative Rota--Baxter subgroup $(K, L)$
  satisfying $K \trianglelefteq H$, $L \trianglelefteq G$, $\phi_g(K) \subseteq K$ for all
  $g \in G$, and $\phi_\ell(h) h^{-1} \in K$ for all $h \in H, \ell \in L$.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.range` and
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.ker`: the image subgroup and kernel ideal of a
  homomorphism of relative Rota--Baxter groups.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.center R`: the center
  $Z(H, G, \phi, R) = (Z^\phi_R(H), \ker(\phi), \phi|, R|)$ where
  $Z^\phi_R(H) = Z(H) \cap \ker(\phi \circ R) \cap \mathrm{Fix}(\phi)$, proved to be an ideal.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.quotientRel`: the quotient relative Rota--Baxter group
  $(H/K, G/L, \overline{\phi}, \overline{R})$ for any ideal
  $(K, L) \trianglelefteq (H, G, \phi, R)$, with canonical projection `Ideal.Quotient.mk`,
  universal property `Ideal.Quotient.lift`, and the First Isomorphism Theorem
  (`Hom.quotientKerEquivRange`, `Hom.quotientKerEquivOfSurjective`).

## Main definitions

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Subgroup`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Subgroup.toRelRotaBaxterGroup`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Subgroup.subtypeHom`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.range`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Ideal`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.ker`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.fixSubgroup`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.centerH`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.centerG`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.center`.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.quotientActFun`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.quotientAct`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.quotientRB`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.quotientRel`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Ideal.Quotient.mk`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Ideal.Quotient.lift`.

## Main results

- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Subgroup.subtypeHom_isEmbedding`: canonical subgroup
  inclusion is an embedding.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Ideal.Quotient.mk_isSurjective`: canonical quotient
  projection is surjective.
- `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.quotientKerEquivRange`,
  `PaperLib.RotaBaxter.RelRotaBaxterGroup.Hom.quotientKerEquivOfSurjective`: the First Isomorphism
  Theorem for relative Rota--Baxter groups.

## References

- L. Guo, H. Lang, and Y. Sheng, *Integration and geometrization of Rota--Baxter Lie algebras*,
  Adv. Math. **387** (2021), 107834, doi:10.1016/j.aim.2021.107834.
- V. G. Bardakov and V. Gubarev, *Rota--Baxter groups, skew left braces, and the Yang--Baxter
  equation*, J. Algebra **596** (2022), 328--351, doi:10.1016/j.jalgebra.2021.12.036.
- J. Jiang, Y. Sheng, and C. Zhu, *Lie theory and cohomology of relative Rota--Baxter operators*,
  J. Lond. Math. Soc. (2024), doi:10.1112/jlms.12863.

## Tags

relative Rota-Baxter group, subgroup, ideal, center, quotient, first isomorphism theorem
-/

public section

open PaperLib.RotaBaxter
open PaperLib.RotaBaxter.RelRotaBaxterGroup (Hom Equiv)

namespace PaperLib.RotaBaxter.RelRotaBaxterGroup

section SubgroupsAndIdeals

variable {H G K L : Type*} [Group H] [Group G] [Group K] [Group L]

/-- A **relative Rota--Baxter subgroup** of $(H, G, \phi, R)$ is a pair $(A, B)$ with $A \le H$,
$B \le G$, $\phi_b(A) \subseteq A$ for all $b \in B$, and $R(A) \subseteq B$. -/
@[ext]
structure Subgroup (R : RelRotaBaxterGroup H G) where
  /-- Subgroup of $H$. -/
  fst : _root_.Subgroup H
  /-- Subgroup of $G$. -/
  snd : _root_.Subgroup G
  /-- $B$-invariance of $A$ under $\phi$. -/
  act_mem' : ∀ l ∈ snd, ∀ k ∈ fst, R.act l k ∈ fst
  /-- $R$ maps $A$ into $B$. -/
  rb_mem' : ∀ k ∈ fst, R k ∈ snd

namespace Subgroup

variable {R : RelRotaBaxterGroup H G}

/-- Closure of $S_1 \le H$ under $\phi_\ell$ for $\ell \in S_2 \le G$. -/
theorem act_mem (S : Subgroup R) {l : G} (hl : l ∈ S.snd) {k : H} (hk : k ∈ S.fst) :
    R.act l k ∈ S.fst :=
  S.act_mem' l hl k hk

/-- Closure of $S_1 \le H$ under the inverse action $\phi_\ell^{-1}$ for $\ell \in S_2 \le G$. -/
theorem act_inv_mem (S : Subgroup R) {l : G} (hl : l ∈ S.snd) {k : H} (hk : k ∈ S.fst) :
    (R.act l).symm k ∈ S.fst := by
  have h : (R.act l).symm k = R.act l⁻¹ k := by
    change (R.act l)⁻¹ k = R.act l⁻¹ k
    rw [MonoidHom.map_inv]
  rw [h]
  exact S.act_mem (S.snd.inv_mem hl) hk

/-- Closure of $(S_1, S_2)$ under the relative Rota--Baxter operator $R : S_1 \to S_2$. -/
theorem rb_mem (S : Subgroup R) {k : H} (hk : k ∈ S.fst) : R k ∈ S.snd :=
  S.rb_mem' k hk

/-- Restricted relative Rota--Baxter group structure on `(S.fst, S.snd)`. -/
@[expose]
def toRelRotaBaxterGroup (S : Subgroup R) : RelRotaBaxterGroup S.fst S.snd where
  act :=
    { toFun l :=
        { toFun k := ⟨R.act l.1 k.1, S.act_mem l.2 k.2⟩
          invFun k := ⟨(R.act l.1).symm k.1, S.act_inv_mem l.2 k.2⟩
          left_inv k := Subtype.ext ((R.act l.1).left_inv k.1)
          right_inv k := Subtype.ext ((R.act l.1).right_inv k.1)
          map_mul' k₁ k₂ := Subtype.ext (MulEquiv.map_mul (R.act l.1) k₁.1 k₂.1) }
      map_one' := by ext k; simp
      map_mul' l₁ l₂ := by ext k; simp }
  toFun k := ⟨R k.1, S.rb_mem k.2⟩
  map_mul_act' k₁ k₂ := Subtype.ext (R.map_mul_act k₁.1 k₂.1)

/-- Coercion of `S.toRelRotaBaxterGroup` applied to `k : S.fst`. -/
@[simp, grind =]
theorem toRelRotaBaxterGroup_apply (S : Subgroup R) (k : S.fst) :
    (S.toRelRotaBaxterGroup k : G) = R k.1 :=
  rfl

/-- Coercion of `S.toRelRotaBaxterGroup.act l k`. -/
@[simp, grind =]
theorem toRelRotaBaxterGroup_act_apply (S : Subgroup R) (l : S.snd) (k : S.fst) :
    (S.toRelRotaBaxterGroup.act l k : H) = R.act l.1 k.1 :=
  rfl

/-- Canonical inclusion homomorphism `S.toRelRotaBaxterGroup → R`. -/
@[expose]
def subtypeHom (S : Subgroup R) : Hom S.toRelRotaBaxterGroup R where
  fst := S.fst.subtype
  snd := S.snd.subtype
  map_rb' _ := rfl
  map_act' _ _ := rfl

/-- First component of `S.subtypeHom`. -/
@[simp, grind =]
theorem subtypeHom_fst (S : Subgroup R) : S.subtypeHom.fst = S.fst.subtype := rfl

/-- Second component of `S.subtypeHom`. -/
@[simp, grind =]
theorem subtypeHom_snd (S : Subgroup R) : S.subtypeHom.snd = S.snd.subtype := rfl

/-- The canonical subgroup inclusion `S.subtypeHom` is an embedding. -/
theorem subtypeHom_isEmbedding (S : Subgroup R) : S.subtypeHom.IsEmbedding :=
  ⟨Subtype.coe_injective, Subtype.coe_injective⟩

end Subgroup

/-- An **ideal** of a relative Rota--Baxter group $(H, G, \phi, R)$ is a relative Rota--Baxter
subgroup $(K, L)$ such that $K \trianglelefteq H$, $L \trianglelefteq G$, $\phi_g(K) \subseteq K$
for all $g \in G$, and $\phi_\ell(h) h^{-1} \in K$ for all $h \in H$ and $\ell \in L$. -/
@[ext]
structure Ideal (R : RelRotaBaxterGroup H G) extends Subgroup R where
  /-- $K$ is normal in $H$. -/
  fst_normal' : fst.Normal
  /-- $L$ is normal in $G$. -/
  snd_normal' : snd.Normal
  /-- $K$ is invariant under $\phi_g$ for all $g \in G$. -/
  act_mem_all' : ∀ (g : G), ∀ k ∈ fst, R.act g k ∈ fst
  /-- Commutator-like ideal condition $\phi_\ell(h) h^{-1} \in K$ for all $\ell \in L, h \in H$. -/
  act_mul_inv_mem' : ∀ l ∈ snd, ∀ h : H, R.act l h * h⁻¹ ∈ fst

namespace Ideal

variable {R : RelRotaBaxterGroup H G}

/-- The first component $K \le H$ of an ideal is a normal subgroup of $H$. -/
instance instFstNormal (I : Ideal R) : I.fst.Normal := I.fst_normal'

/-- The second component $L \le G$ of an ideal is a normal subgroup of $G$. -/
instance instSndNormal (I : Ideal R) : I.snd.Normal := I.snd_normal'

/-- Invariance of $I_1 \trianglelefteq H$ under $\phi_g$ for every $g \in G$. -/
theorem act_mem_all (I : Ideal R) (g : G) {k : H} (hk : k ∈ I.fst) : R.act g k ∈ I.fst :=
  I.act_mem_all' g k hk

/-- Ideal condition $\phi_\ell(h) h^{-1} \in I_1$ for $\ell \in I_2$ and $h \in H$. -/
theorem act_mul_inv_mem (I : Ideal R) {l : G} (hl : l ∈ I.snd) (h : H) :
    R.act l h * h⁻¹ ∈ I.fst :=
  I.act_mul_inv_mem' l hl h

/-- Equivalent form of `act_mul_inv_mem`: $h^{-1} \phi_\ell(h) \in K$ when $K$ is normal. -/
theorem inv_mul_act_mem (I : Ideal R) {l : G} (hl : l ∈ I.snd) (h : H) :
    h⁻¹ * R.act l h ∈ I.fst := by
  have h1 := I.act_mul_inv_mem hl h
  have hconj := I.fst_normal'.conj_mem (R.act l h * h⁻¹) h1 h⁻¹
  simpa [mul_assoc] using hconj

end Ideal

/-- The **image** of a relative Rota--Baxter homomorphism $f : R \to S$ as a relative Rota--Baxter
subgroup of $S$. -/
@[expose]
def Hom.range {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    Subgroup S where
  fst := f.fst.range
  snd := f.snd.range
  act_mem' := by
    rintro _ ⟨g, rfl⟩ _ ⟨h, rfl⟩
    exact ⟨R.act g h, f.map_act g h⟩
  rb_mem' := by
    rintro _ ⟨h, rfl⟩
    exact ⟨R h, f.map_rb h⟩

/-- First component of `Hom.range f`. -/
@[simp, grind =]
theorem Hom.range_fst {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    (Hom.range f).fst = f.fst.range := rfl

/-- Second component of `Hom.range f`. -/
@[simp, grind =]
theorem Hom.range_snd {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    (Hom.range f).snd = f.snd.range := rfl

/-- The **kernel** of a relative Rota--Baxter homomorphism $f : R \to S$ as an ideal of $R$. -/
@[expose]
def Hom.ker {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    Ideal R where
  fst := f.fst.ker
  snd := f.snd.ker
  act_mem' l hl k hk := by
    rw [MonoidHom.mem_ker, f.map_act, MonoidHom.mem_ker.mp hl, MonoidHom.mem_ker.mp hk,
      MulEquiv.map_one]
  rb_mem' k hk := by
    rw [MonoidHom.mem_ker, f.map_rb, MonoidHom.mem_ker.mp hk, S.map_one]
  fst_normal' := f.fst.normal_ker
  snd_normal' := f.snd.normal_ker
  act_mem_all' g k hk := by
    rw [MonoidHom.mem_ker, f.map_act, MonoidHom.mem_ker.mp hk, MulEquiv.map_one]
  act_mul_inv_mem' l hl h := by
    rw [MonoidHom.mem_ker, MonoidHom.map_mul, MonoidHom.map_inv, f.map_act,
      MonoidHom.mem_ker.mp hl, MonoidHom.map_one, MulAut.one_apply, mul_inv_cancel]

/-- First component of `Hom.ker f`. -/
@[simp, grind =]
theorem Hom.ker_fst {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    (Hom.ker f).fst = f.fst.ker := rfl

/-- Second component of `Hom.ker f`. -/
@[simp, grind =]
theorem Hom.ker_snd {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    (Hom.ker f).snd = f.snd.ker := rfl

end SubgroupsAndIdeals

section Center

variable {H G : Type*} [Group H] [Group G] (R : RelRotaBaxterGroup H G)

/-- Fixed-point subgroup $\mathrm{Fix}(\phi) = \{x \in H \mid \forall g \in G,\; \phi_g(x) = x\}$.
-/
@[expose]
def fixSubgroup : _root_.Subgroup H where
  carrier := {x : H | ∀ g : G, R.act g x = x}
  mul_mem' {a b} ha hb g := by rw [MulEquiv.map_mul, ha g, hb g]
  one_mem' g := MulEquiv.map_one (R.act g)
  inv_mem' {a} ha g := by rw [MulEquiv.map_inv, ha g]

/-- Membership characterization for `fixSubgroup R`. -/
@[grind =]
theorem mem_fixSubgroup {R : RelRotaBaxterGroup H G} {x : H} :
    x ∈ fixSubgroup R ↔ ∀ g : G, R.act g x = x := Iff.rfl

/-- First component $Z^\phi_R(H) = Z(H) \cap \ker(\phi \circ R) \cap \mathrm{Fix}(\phi)$ of the
center of a relative Rota--Baxter group $(H, G, \phi, R)$. -/
@[expose]
def centerH : _root_.Subgroup H where
  carrier := {x : H | x ∈ _root_.Subgroup.center H ∧ R.act (R x) = 1 ∧ ∀ g : G, R.act g x = x}
  mul_mem' {a b} ha hb := by
    refine ⟨(_root_.Subgroup.center H).mul_mem ha.1 hb.1, ?_,
      fun g ↦ by rw [MulEquiv.map_mul, ha.2.2 g, hb.2.2 g]⟩
    have hmul : R (a * b) = R a * R b := by
      have h := R.map_mul_act a b
      rw [ha.2.1, MulAut.one_apply] at h
      exact h.symm
    rw [hmul, MonoidHom.map_mul, ha.2.1, hb.2.1, one_mul]
  one_mem' := ⟨(_root_.Subgroup.center H).one_mem, by rw [R.map_one, MonoidHom.map_one],
    fun g ↦ MulEquiv.map_one (R.act g)⟩
  inv_mem' {a} ha := by
    refine ⟨(_root_.Subgroup.center H).inv_mem ha.1, ?_,
      fun g ↦ by rw [MulEquiv.map_inv, ha.2.2 g]⟩
    have hinv : R a⁻¹ = (R a)⁻¹ := by
      have h := R.map_mul_act a a⁻¹
      rw [ha.2.1, MulAut.one_apply, mul_inv_cancel, R.map_one] at h
      exact mul_left_cancel (a := R a) (by rw [h, mul_inv_cancel])
    rw [hinv, MonoidHom.map_inv, ha.2.1, inv_one]

/-- Membership characterization for `centerH R`. -/
@[grind =]
theorem mem_centerH {R : RelRotaBaxterGroup H G} {x : H} :
    x ∈ centerH R ↔ x ∈ _root_.Subgroup.center H ∧ R.act (R x) = 1 ∧ ∀ g : G, R.act g x = x :=
  Iff.rfl

/-- Second component $\ker(\phi)$ of the center of $(H, G, \phi, R)$. -/
@[expose]
def centerG : _root_.Subgroup G := R.act.ker

/-- Membership characterization for `centerG R`. -/
@[simp, grind =]
theorem mem_centerG {R : RelRotaBaxterGroup H G} {g : G} : g ∈ centerG R ↔ R.act g = 1 := Iff.rfl

/-- The **center** $Z(H, G, \phi, R) = (Z^\phi_R(H), \ker(\phi), \phi|, R|)$ of a relative
Rota--Baxter group, as an ideal of $R$. -/
@[expose]
def center : Ideal R where
  fst := centerH R
  snd := centerG R
  act_mem' l _ k hk := by
    rw [mem_centerH]
    obtain ⟨hcz, hR, hfix⟩ := hk
    refine ⟨?_, ?_, ?_⟩
    · rw [hfix l]; exact hcz
    · rw [hfix l]; exact hR
    · intro g; rw [hfix l]; exact hfix g
  rb_mem' k hk := by
    rw [mem_centerG]
    exact hk.2.1
  fst_normal' := ⟨fun n hn h ↦ by
    have hcomm : h * n * h⁻¹ = n := by
      rw [_root_.Subgroup.mem_center_iff.mp hn.1 h, mul_inv_cancel_right]
    rw [hcomm]
    exact hn⟩
  snd_normal' := R.act.normal_ker
  act_mem_all' g k hk := by
    rw [hk.2.2 g]
    exact hk
  act_mul_inv_mem' l hl h := by
    rw [mem_centerG.mp hl, MulAut.one_apply, mul_inv_cancel]
    exact (centerH R).one_mem

/-- First component of `center R`. -/
@[simp, grind =]
theorem center_fst : (center R).fst = centerH R := rfl

/-- Second component of `center R`. -/
@[simp, grind =]
theorem center_snd : (center R).snd = centerG R := rfl

end Center

section QuotientAndIsomorphism

variable {H G K L : Type*} [Group H] [Group G] [Group K] [Group L]

/-- Induced action of `g : G` on `H ⧸ I.fst`. -/
@[expose]
def quotientActFun {R : RelRotaBaxterGroup H G} (I : Ideal R) (g : G) :
    MulAut (H ⧸ I.fst) :=
  let toF : H ⧸ I.fst →* H ⧸ I.fst :=
    QuotientGroup.lift I.fst ((QuotientGroup.mk' I.fst).comp (R.act g).toMonoidHom)
      fun k hk ↦ by
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact I.act_mem_all g hk
  let invF : H ⧸ I.fst →* H ⧸ I.fst :=
    QuotientGroup.lift I.fst ((QuotientGroup.mk' I.fst).comp (R.act g⁻¹).toMonoidHom)
      fun k hk ↦ by
        simp only [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
          QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
        exact I.act_mem_all g⁻¹ hk
  { toFun := toF
    invFun := invF
    left_inv q := QuotientGroup.induction_on q fun h ↦ by
      simp only [toF, invF, QuotientGroup.lift_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        QuotientGroup.mk'_apply, MonoidHom.map_inv, MulAut.inv_apply_self]
    right_inv q := QuotientGroup.induction_on q fun h ↦ by
      simp only [toF, invF, QuotientGroup.lift_mk, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
        QuotientGroup.mk'_apply, MonoidHom.map_inv, MulAut.apply_inv_self]
    map_mul' := toF.map_mul }

/-- Evaluation of `quotientActFun` on coset representatives. -/
@[simp, grind =]
theorem quotientActFun_mk {R : RelRotaBaxterGroup H G} (I : Ideal R) (g : G) (h : H) :
    quotientActFun I g (QuotientGroup.mk h) = QuotientGroup.mk (R.act g h) :=
  rfl

/-- Quotient action homomorphism `G ⧸ I.snd →* MulAut (H ⧸ I.fst)`. -/
@[expose]
def quotientAct {R : RelRotaBaxterGroup H G} (I : Ideal R) :
    G ⧸ I.snd →* MulAut (H ⧸ I.fst) :=
  QuotientGroup.lift I.snd
    { toFun := quotientActFun I
      map_one' := by
        ext q
        refine QuotientGroup.induction_on q fun h ↦ ?_
        change quotientActFun I 1 (QuotientGroup.mk h) = QuotientGroup.mk h
        rw [quotientActFun_mk, MonoidHom.map_one, MulAut.one_apply]
      map_mul' g₁ g₂ := by
        ext q
        refine QuotientGroup.induction_on q fun h ↦ ?_
        change quotientActFun I (g₁ * g₂) (QuotientGroup.mk h) =
          quotientActFun I g₁ (quotientActFun I g₂ (QuotientGroup.mk h))
        rw [quotientActFun_mk, quotientActFun_mk, quotientActFun_mk, MonoidHom.map_mul,
          MulAut.mul_apply] }
    fun l hl ↦ by
      rw [MonoidHom.mem_ker]
      ext q
      refine QuotientGroup.induction_on q fun h ↦ ?_
      change (quotientActFun I l) (QuotientGroup.mk h) = QuotientGroup.mk h
      rw [quotientActFun_mk, QuotientGroup.eq]
      simpa [mul_inv_rev] using I.fst.inv_mem (I.inv_mul_act_mem hl h)

/-- Evaluation of `quotientAct` on coset representatives. -/
@[simp, grind =]
theorem quotientAct_mk {R : RelRotaBaxterGroup H G} (I : Ideal R) (g : G) :
    quotientAct I (QuotientGroup.mk g) = quotientActFun I g :=
  rfl

/-- Quotient relative Rota--Baxter map `H ⧸ I.fst → G ⧸ I.snd`. -/
@[expose]
def quotientRB {R : RelRotaBaxterGroup H G} (I : Ideal R) (q : H ⧸ I.fst) : G ⧸ I.snd :=
  Quotient.liftOn' q (fun h ↦ QuotientGroup.mk (R h)) fun h₁ h₂ hab ↦ by
    rw [QuotientGroup.leftRel_apply] at hab
    rw [QuotientGroup.eq]
    have hr := R.map_mul_act h₁ ((R.act (R h₁)).symm (h₁⁻¹ * h₂))
    have hact_eq : h₁ * R.act (R h₁) ((R.act (R h₁)).symm (h₁⁻¹ * h₂)) = h₂ := by
      simp
    rw [hact_eq] at hr
    have hmem : (R.act (R h₁)).symm (h₁⁻¹ * h₂) ∈ I.fst := by
      have heq : (R.act (R h₁)).symm (h₁⁻¹ * h₂) = R.act (R h₁)⁻¹ (h₁⁻¹ * h₂) := by
        change (R.act (R h₁))⁻¹ (h₁⁻¹ * h₂) = R.act (R h₁)⁻¹ (h₁⁻¹ * h₂)
        rw [MonoidHom.map_inv]
      rw [heq]
      exact I.act_mem_all (R h₁)⁻¹ hab
    have hrb_mem : R ((R.act (R h₁)).symm (h₁⁻¹ * h₂)) ∈ I.snd := I.rb_mem hmem
    have heq2 : (R h₁)⁻¹ * R h₂ = R ((R.act (R h₁)).symm (h₁⁻¹ * h₂)) := by
      rw [← hr]
      group
    rw [heq2]
    exact hrb_mem

/-- Evaluation of `quotientRB` on coset representatives. -/
@[simp, grind =]
theorem quotientRB_mk {R : RelRotaBaxterGroup H G} (I : Ideal R) (h : H) :
    quotientRB I (QuotientGroup.mk h) = QuotientGroup.mk (R h) :=
  rfl

/-- The **quotient relative Rota--Baxter group** $(H/K, G/L, \overline{\phi}, \overline{R})$
associated to an ideal $(K, L)$ of $(H, G, \phi, R)$. -/
@[expose]
def quotientRel {R : RelRotaBaxterGroup H G} (I : Ideal R) :
    RelRotaBaxterGroup (H ⧸ I.fst) (G ⧸ I.snd) where
  act := quotientAct I
  toFun := quotientRB I
  map_mul_act' q₁ q₂ := QuotientGroup.induction_on q₁ fun h₁ ↦
    QuotientGroup.induction_on q₂ fun h₂ ↦ by
      change QuotientGroup.mk (R h₁) * QuotientGroup.mk (R h₂) =
        quotientRB I (QuotientGroup.mk h₁ * quotientAct I (QuotientGroup.mk (R h₁))
          (QuotientGroup.mk h₂))
      have hact : quotientAct I (QuotientGroup.mk (R h₁)) (QuotientGroup.mk h₂) =
          QuotientGroup.mk (R.act (R h₁) h₂) := by
        change quotientActFun I (R h₁) (QuotientGroup.mk h₂) = QuotientGroup.mk (R.act (R h₁) h₂)
        rw [quotientActFun_mk]
      rw [hact, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul]
      change QuotientGroup.mk (R h₁ * R h₂) = QuotientGroup.mk (R (h₁ * R.act (R h₁) h₂))
      rw [R.map_mul_act]

/-- Evaluation of `quotientRel I` on coset representatives. -/
@[simp, grind =]
theorem quotientRel_mk {R : RelRotaBaxterGroup H G} (I : Ideal R) (h : H) :
    quotientRel I (QuotientGroup.mk h) = QuotientGroup.mk (R h) :=
  rfl

/-- Evaluation of `(quotientRel I).act` on coset representatives. -/
@[simp, grind =]
theorem quotientRel_act_mk {R : RelRotaBaxterGroup H G} (I : Ideal R) (g : G) (h : H) :
    (quotientRel I).act (QuotientGroup.mk g) (QuotientGroup.mk h) =
      QuotientGroup.mk (R.act g h) := by
  change quotientActFun I g (QuotientGroup.mk h) = QuotientGroup.mk (R.act g h)
  rw [quotientActFun_mk]

namespace Ideal

/-- Canonical surjective quotient homomorphism `R → quotientRel I`. -/
@[expose]
def Quotient.mk {R : RelRotaBaxterGroup H G} (I : Ideal R) : Hom R (quotientRel I) where
  fst := QuotientGroup.mk' I.fst
  snd := QuotientGroup.mk' I.snd
  map_rb' _ := rfl
  map_act' g h := (quotientRel_act_mk I g h).symm

/-- First component of `Quotient.mk I`. -/
@[simp, grind =]
theorem Quotient.mk_fst {R : RelRotaBaxterGroup H G} (I : Ideal R) (h : H) :
    (Quotient.mk I).fst h = QuotientGroup.mk h := rfl

/-- Second component of `Quotient.mk I`. -/
@[simp, grind =]
theorem Quotient.mk_snd {R : RelRotaBaxterGroup H G} (I : Ideal R) (g : G) :
    (Quotient.mk I).snd g = QuotientGroup.mk g := rfl

/-- The canonical quotient homomorphism `Quotient.mk I` is surjective. -/
theorem Quotient.mk_isSurjective {R : RelRotaBaxterGroup H G} (I : Ideal R) :
    (Quotient.mk I).IsSurjective :=
  ⟨QuotientGroup.mk_surjective, QuotientGroup.mk_surjective⟩

/-- Universal property of the quotient relative Rota--Baxter group. -/
@[expose]
def Quotient.lift {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L} (I : Ideal R)
    (f : Hom R S) (hfst : ∀ k ∈ I.fst, f.fst k = 1) (hsnd : ∀ l ∈ I.snd, f.snd l = 1) :
    Hom (quotientRel I) S where
  fst := QuotientGroup.lift I.fst f.fst (fun k hk ↦ MonoidHom.mem_ker.mpr (hfst k hk))
  snd := QuotientGroup.lift I.snd f.snd (fun l hl ↦ MonoidHom.mem_ker.mpr (hsnd l hl))
  map_rb' q := QuotientGroup.induction_on q fun h ↦ by
    change QuotientGroup.lift I.snd f.snd _ (QuotientGroup.mk (R h)) =
      S (QuotientGroup.lift I.fst f.fst _ (QuotientGroup.mk h))
    rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk, f.map_rb]
  map_act' qg qh := QuotientGroup.induction_on qg fun g ↦
    QuotientGroup.induction_on qh fun h ↦ by
      rw [quotientRel_act_mk]
      rw [QuotientGroup.lift_mk, QuotientGroup.lift_mk, QuotientGroup.lift_mk, f.map_act]

/-- First component of `Ideal.Quotient.lift` on coset representatives. -/
@[simp, grind =]
theorem Quotient.lift_mk_fst {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
    (I : Ideal R) (f : Hom R S) (hfst : ∀ k ∈ I.fst, f.fst k = 1)
    (hsnd : ∀ l ∈ I.snd, f.snd l = 1) (h : H) :
    (Ideal.Quotient.lift I f hfst hsnd).fst (QuotientGroup.mk h) = f.fst h :=
  rfl

/-- Second component of `Ideal.Quotient.lift` on coset representatives. -/
@[simp, grind =]
theorem Quotient.lift_mk_snd {R : RelRotaBaxterGroup H G} {S : RelRotaBaxterGroup K L}
    (I : Ideal R) (f : Hom R S) (hfst : ∀ k ∈ I.fst, f.fst k = 1)
    (hsnd : ∀ l ∈ I.snd, f.snd l = 1) (g : G) :
    (Ideal.Quotient.lift I f hfst hsnd).snd (QuotientGroup.mk g) = f.snd g :=
  rfl

end Ideal

/-- **First Isomorphism Theorem (range form)**:
`quotientRel (Hom.ker f) ≃ (Hom.range f).toRelRotaBaxterGroup`. -/
noncomputable def Hom.quotientKerEquivRange {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (f : Hom R S) :
    Equiv (quotientRel (Hom.ker f)) (Hom.range f).toRelRotaBaxterGroup :=
  RelRotaBaxterGroup.Equiv.ofBijective
    (Ideal.Quotient.lift (Hom.ker f)
      { fst := f.fst.rangeRestrict
        snd := f.snd.rangeRestrict
        map_rb' h := Subtype.ext (f.map_rb h)
        map_act' g h := Subtype.ext (f.map_act g h) }
      (fun k hk ↦ Subtype.ext (MonoidHom.mem_ker.mp hk))
      (fun l hl ↦ Subtype.ext (MonoidHom.mem_ker.mp hl)))
    ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [Ideal.Quotient.lift_mk_fst, Ideal.Quotient.lift_mk_fst] at hq
        have hval : f.fst h₁ = f.fst h₂ := congrArg Subtype.val hq
        rw [QuotientGroup.eq]
        change f.fst (h₁⁻¹ * h₂) = 1
        rw [MonoidHom.map_mul, MonoidHom.map_inv, hval, inv_mul_cancel],
      fun ⟨y, hy⟩ ↦ let ⟨h, hh⟩ := hy; ⟨QuotientGroup.mk h, Subtype.ext hh⟩⟩
    ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [Ideal.Quotient.lift_mk_snd, Ideal.Quotient.lift_mk_snd] at hq
        have hval : f.snd g₁ = f.snd g₂ := congrArg Subtype.val hq
        rw [QuotientGroup.eq]
        change f.snd (g₁⁻¹ * g₂) = 1
        rw [MonoidHom.map_mul, MonoidHom.map_inv, hval, inv_mul_cancel],
      fun ⟨z, hz⟩ ↦ let ⟨g, hg⟩ := hz; ⟨QuotientGroup.mk g, Subtype.ext hg⟩⟩

/-- First component of `Hom.quotientKerEquivRange f` on coset representatives. -/
@[grind =]
theorem Hom.quotientKerEquivRange_fst_mk {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (f : Hom R S) (h : H) :
    ((Hom.quotientKerEquivRange f).fst (QuotientGroup.mk h) : K) = f.fst h := by
  change ((RelRotaBaxterGroup.Equiv.ofBijective (S := (Hom.range f).toRelRotaBaxterGroup)
    _ _ _).fst (QuotientGroup.mk h) : K) = f.fst h
  exact congrArg Subtype.val
    ((RelRotaBaxterGroup.Equiv.ofBijective_fst _ _ _ (QuotientGroup.mk h)).trans
      (Ideal.Quotient.lift_mk_fst _ _ _ _ h))

/-- Second component of `Hom.quotientKerEquivRange f` on coset representatives. -/
@[grind =]
theorem Hom.quotientKerEquivRange_snd_mk {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (f : Hom R S) (g : G) :
    ((Hom.quotientKerEquivRange f).snd (QuotientGroup.mk g) : L) = f.snd g := by
  change ((RelRotaBaxterGroup.Equiv.ofBijective (S := (Hom.range f).toRelRotaBaxterGroup)
    _ _ _).snd (QuotientGroup.mk g) : L) = f.snd g
  exact congrArg Subtype.val
    ((RelRotaBaxterGroup.Equiv.ofBijective_snd _ _ _ (QuotientGroup.mk g)).trans
      (Ideal.Quotient.lift_mk_snd _ _ _ _ g))

/-- **First Isomorphism Theorem (surjective form)**: if $(\psi, \eta) : R \to S$ is surjective on
both components, then `quotientRel (Hom.ker f) ≃ S`. -/
noncomputable def Hom.quotientKerEquivOfSurjective {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (f : Hom R S) (hf : f.IsSurjective) :
    Equiv (quotientRel (Hom.ker f)) S :=
  RelRotaBaxterGroup.Equiv.ofBijective
    (Ideal.Quotient.lift (Hom.ker f) f
      (fun k hk ↦ MonoidHom.mem_ker.mp hk) (fun l hl ↦ MonoidHom.mem_ker.mp hl))
    ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨h₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨h₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [Ideal.Quotient.lift_mk_fst, Ideal.Quotient.lift_mk_fst] at hq
        rw [QuotientGroup.eq]
        change f.fst (h₁⁻¹ * h₂) = 1
        rw [MonoidHom.map_mul, MonoidHom.map_inv, hq, inv_mul_cancel],
      fun y ↦ let ⟨h, hh⟩ := hf.1 y; ⟨QuotientGroup.mk h, hh⟩⟩
    ⟨fun q₁ q₂ hq ↦ by
        obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
        obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
        rw [Ideal.Quotient.lift_mk_snd, Ideal.Quotient.lift_mk_snd] at hq
        rw [QuotientGroup.eq]
        change f.snd (g₁⁻¹ * g₂) = 1
        rw [MonoidHom.map_mul, MonoidHom.map_inv, hq, inv_mul_cancel],
      fun z ↦ let ⟨g, hg⟩ := hf.2 z; ⟨QuotientGroup.mk g, hg⟩⟩

/-- First component of `Hom.quotientKerEquivOfSurjective f hf` on coset representatives. -/
@[grind =]
theorem Hom.quotientKerEquivOfSurjective_fst_mk {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (f : Hom R S) (hf : f.IsSurjective) (h : H) :
    (Hom.quotientKerEquivOfSurjective f hf).fst (QuotientGroup.mk h) = f.fst h := by
  change (RelRotaBaxterGroup.Equiv.ofBijective _ _ _).fst (QuotientGroup.mk h) = f.fst h
  exact (RelRotaBaxterGroup.Equiv.ofBijective_fst _ _ _ (QuotientGroup.mk h)).trans
    (Ideal.Quotient.lift_mk_fst _ _ _ _ h)

/-- Second component of `Hom.quotientKerEquivOfSurjective f hf` on coset representatives. -/
@[grind =]
theorem Hom.quotientKerEquivOfSurjective_snd_mk {R : RelRotaBaxterGroup H G}
    {S : RelRotaBaxterGroup K L} (f : Hom R S) (hf : f.IsSurjective) (g : G) :
    (Hom.quotientKerEquivOfSurjective f hf).snd (QuotientGroup.mk g) = f.snd g := by
  change (RelRotaBaxterGroup.Equiv.ofBijective _ _ _).snd (QuotientGroup.mk g) = f.snd g
  exact (RelRotaBaxterGroup.Equiv.ofBijective_snd _ _ _ (QuotientGroup.mk g)).trans
    (Ideal.Quotient.lift_mk_snd _ _ _ _ g)

end QuotientAndIsomorphism

end PaperLib.RotaBaxter.RelRotaBaxterGroup
