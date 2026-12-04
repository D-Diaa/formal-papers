module

public import PaperLib.FieldTheory.Galois.SemilinearGroup.Basic

/-!
# Semilinear Group Actions, Irreducible Subgroup Actions, and Enveloping Subring Fields

Building on `PaperLib.SemilinearGroup.semilinearGroup`,
`PaperLib.SemilinearGroup.semilinearGroupOfEquiv`, and
`PaperLib.SemilinearGroup.semilinearMulSubgroupOfEquiv`, this module develops the
representation-theoretic bridge from distributive group actions on abelian groups to
$1$-dimensional general semilinear groups over finite fields. All results are proved
unconditionally under standard Lean axioms:

1. **Action homomorphism, kernel, image, and additive-equivalence transport**: for a group $H$
   acting distributively on an abelian group $A$, we construct the canonical action homomorphism
   $H \to* (A \simeq_{\mathbb{Z}} A)$, its normal kernel $\mathbf{C}_H(A)$, its action image
   $\overline{H} \le (A \simeq_{\mathbb{Z}} A)$, the first-isomorphism group equivalence
   $H / \mathbf{C}_H(A) \simeq* \overline{H}$, transported action homomorphisms and action images
   $\overline{H}_e \le (B \simeq_{\mathbb{Z}} B)$ along additive equivalences $e : A \simeq_+ B$
   with canonical isomorphism $\overline{H} \simeq* \overline{H}_e$, and the subtype lift
   `PaperLib.SemilinearGroup.actionImageSubgroup` with conjugation equivariance of fixed additive
   subgroups.
2. **Semilinear actions via additive equivalences**: we define
   `PaperLib.SemilinearGroup.IsSemilinearActionVia` for $(H, A, e)$ with $e : A \simeq_+ R$, prove
   its characterization via $\overline{H}_e \le \Gamma(R)$ and invariance under equivariant group
   and additive isomorphisms, and exhibit concrete positive and negative examples on
   $(\mathbb{Z}/3\mathbb{Z})^\times$ and $\mathrm{Aut}_{\mathbb{Z}}(\mathrm{GF}(9))$.
3. **Irreducible additive-subgroup actions**: we define
   `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction` requiring every $G$-invariant additive
   subgroup of $A$ to be $\bot$ or $\top$, establish transfer across equivariant isomorphisms and
   descent to `PaperLib.SemilinearGroup.actionImage`, and exhibit concrete positive and negative
   examples via $\Gamma_0(F)$ over any division ring $F$ and
   $\mathrm{Aut}_{\mathbb{Z}}(\mathbb{Z}/4\mathbb{Z})$.
4. **Enveloping subring fields and embedding into $\Gamma(F)$**: for a commutative subgroup
   $M \le \overline{H}$ acting irreducibly on additive subgroups of $A$, we construct the
   commutative enveloping subring $\mathbb{Z}[M] \le \mathrm{End}_{\mathbb{Z}}(A)$, prove
   injectivity of nonzero elements, domain structure on nontrivial $A$, finite-field structure
   when $A$ is finite and nontrivial, and the evaluation isomorphism $A \simeq_+ \mathbb{Z}[M]$
   at any nonzero $v_0 \in A \setminus \{0\}$. When $M \trianglelefteq \overline{H}$ is also
   normal, we prove that the action of $H$ on $A$ is semilinear via this evaluation
   isomorphism while $M$ maps into the multiplication subgroup $\Gamma_0(A, e)$.

## Main declarations

- `PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv`,
  `PaperLib.SemilinearGroup.actionKernel`, `PaperLib.SemilinearGroup.actionImage`,
  `PaperLib.SemilinearGroup.quotientActionKernelEquivActionImage`: canonical action homomorphism
  $H \to* (A \simeq_{\mathbb{Z}} A)$, normal kernel $\mathbf{C}_H(A)$, action image
  $\overline{H}$, and first-isomorphism group equivalence
  $H / \mathbf{C}_H(A) \simeq* \overline{H}$.
- `PaperLib.SemilinearGroup.actionHomOfEquiv`, `PaperLib.SemilinearGroup.actionImageOfEquiv`,
  `PaperLib.SemilinearGroup.actionImageEquivOfEquiv`,
  `PaperLib.SemilinearGroup.actionImageSubgroup`,
  `PaperLib.SemilinearGroup.fixedAddSubgroup_actionImageSubgroup_map_conj`: transported action
  homomorphism and image $\overline{H}_e$, canonical isomorphism
  $\overline{H} \simeq* \overline{H}_e$, subtype subgroup lift, and conjugation equivariance of
  fixed additive subgroups.
- `PaperLib.SemilinearGroup.IsSemilinearActionVia`,
  `PaperLib.SemilinearGroup.isSemilinearActionVia_iff_actionImageOfEquiv_le`,
  `PaperLib.SemilinearGroup.isSemilinearActionVia_trans_iff`,
  `PaperLib.SemilinearGroup.isSemilinearActionVia_zmod_three`,
  `PaperLib.SemilinearGroup.not_isSemilinearActionVia_galoisField_three_two`: semilinearity of a
  distributive action via $e : A \simeq_+ R$, transported characterization, equivariant invariance,
  and concrete examples.
- `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction`,
  `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction.of_equiv`,
  `PaperLib.SemilinearGroup.isIrreducibleAddSubgroupAction_congr`,
  `PaperLib.SemilinearGroup.isIrreducibleAddSubgroupAction_actionImage_iff`,
  `PaperLib.SemilinearGroup.isIrreducibleAddSubgroupAction_semilinearMulSubgroup`,
  `PaperLib.SemilinearGroup.not_isIrreducibleAddSubgroupAction_zmod_four`: irreducibility on
  additive subgroups, equivalence and action-image invariance, and concrete examples.
- `PaperLib.SemilinearGroup.envelopingGenSet`, `PaperLib.SemilinearGroup.envelopingSubring`,
  `PaperLib.SemilinearGroup.instCommRingEnvelopingSubring`,
  `PaperLib.SemilinearGroup.injective_of_mem_envelopingSubring_of_ne_zero`,
  `PaperLib.SemilinearGroup.isDomain_envelopingSubring`,
  `PaperLib.SemilinearGroup.fieldEnvelopingSubring`,
  `PaperLib.SemilinearGroup.envelopingSubringEvalAddHom`,
  `PaperLib.SemilinearGroup.envelopingSubringEvalAddEquiv`: enveloping subring
  $\mathbb{Z}[M] \le \mathrm{End}_{\mathbb{Z}}(A)$, domain and finite-field structures, and
  evaluation additive isomorphism $A \simeq_+ \mathbb{Z}[M]$.
- `PaperLib.SemilinearGroup.isSemilinearActionVia_envelopingSubringEvalAddEquiv`,
  `PaperLib.SemilinearGroup.actionImageSubgroup_le_semilinearMulSubgroupOfEquiv`,
  `PaperLib.SemilinearGroup.exists_isSemilinearActionVia_of_normal_abelian_irreducible`: embedding
  of irreducible actions with normal commutative subgroups into $1$-dimensional semilinear groups
  over finite fields.

## References

- B. Huppert, *Endliche Gruppen I*, Springer (1967), doi:10.1007/978-3-642-64981-3.
- I. M. Isaacs, *Finite Group Theory*, Graduate Studies in Mathematics, American Mathematical
  Society (2008), doi:10.1090/gsm/092.

## Tags

semilinear group, enveloping subring, Schur's lemma, irreducible group action, finite field
-/

public section

namespace PaperLib.SemilinearGroup

section ActionHomKernelAndImage

variable {H A : Type*} [Group H] [AddCommGroup A] [DistribMulAction H A]

variable (H A) in
/-- The canonical group homomorphism $H \to* (A \simeq_{\mathbb{Z}} A)$ induced by a distributive
multiplicative action of a group $H$ on an abelian group $A$. -/
def distribMulActionToIntLinearEquiv : H →* (A ≃ₗ[ℤ] A) where
  toFun h := (DistribMulAction.toAddEquiv A h).toIntLinearEquiv
  map_one' := by
    ext a
    simp
  map_mul' h₁ h₂ := by
    ext a
    simp [mul_smul]

/-- Definitional unfolding of `PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv`. -/
lemma distribMulActionToIntLinearEquiv_def (h : H) :
    distribMulActionToIntLinearEquiv H A h =
      (DistribMulAction.toAddEquiv A h).toIntLinearEquiv := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv` at $h \in H$ on
$a \in A$ yields $h \cdot a$. -/
@[simp, grind =] theorem distribMulActionToIntLinearEquiv_apply (h : H) (a : A) :
    distribMulActionToIntLinearEquiv H A h a = h • a := by
  rfl

/-- Evaluating the inverse of `PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv` at
$h \in H$ on $a \in A$ yields $h^{-1} \cdot a$. -/
@[simp, grind =] theorem distribMulActionToIntLinearEquiv_symm_apply (h : H) (a : A) :
    (distribMulActionToIntLinearEquiv H A h).symm a = h⁻¹ • a := by
  rfl

variable (H A) in
/-- The kernel $\mathbf{C}_H(A) := \{h \in H \mid \forall a \in A,\; h \cdot a = a\}$ of the
distributive action of $H$ on $A$. -/
@[expose] def actionKernel : Subgroup H :=
  (distribMulActionToIntLinearEquiv H A).ker

/-- Definitional unfolding of `PaperLib.SemilinearGroup.actionKernel`. -/
lemma actionKernel_def :
    actionKernel H A = (distribMulActionToIntLinearEquiv H A).ker := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.actionKernel` $H\ A$ holds if and only if $h$ fixes
every element of $A$. -/
theorem mem_actionKernel_iff {h : H} :
    h ∈ actionKernel H A ↔ ∀ a : A, h • a = a := by
  simp [actionKernel_def, MonoidHom.mem_ker, LinearEquiv.ext_iff]

/-- The action kernel $\mathbf{C}_H(A)$ is a normal subgroup of $H$. -/
instance normal_actionKernel : (actionKernel H A).Normal := by
  rw [actionKernel_def]
  infer_instance

variable (H A) in
/-- The action image $\overline{H} \le (A \simeq_{\mathbb{Z}} A)$ of $H$ under
`PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv`. -/
@[expose] def actionImage : Subgroup (A ≃ₗ[ℤ] A) :=
  (distribMulActionToIntLinearEquiv H A).range

/-- Definitional unfolding of `PaperLib.SemilinearGroup.actionImage`. -/
lemma actionImage_def :
    actionImage H A = (distribMulActionToIntLinearEquiv H A).range := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.actionImage` $H\ A$ holds if and only if $g$ is induced
by some $h \in H$. -/
theorem mem_actionImage_iff {g : A ≃ₗ[ℤ] A} :
    g ∈ actionImage H A ↔ ∃ h : H, distribMulActionToIntLinearEquiv H A h = g :=
  MonoidHom.mem_range

/-- When $H$ is finite, the action image `PaperLib.SemilinearGroup.actionImage` $H\ A$ is
finite. -/
instance instFiniteActionImage [Finite H] : Finite (actionImage H A) :=
  Finite.of_surjective _ (distribMulActionToIntLinearEquiv H A).rangeRestrict_surjective

variable (H A) in
/-- The canonical first-isomorphism group equivalence $H / \mathbf{C}_H(A) \simeq* \overline{H}$
between the quotient by the action kernel and the action image in $A \simeq_{\mathbb{Z}} A$. -/
noncomputable def quotientActionKernelEquivActionImage :
    (H ⧸ actionKernel H A) ≃* actionImage H A :=
  QuotientGroup.quotientKerEquivRange (distribMulActionToIntLinearEquiv H A)

/-- Definitional unfolding of `PaperLib.SemilinearGroup.quotientActionKernelEquivActionImage`. -/
lemma quotientActionKernelEquivActionImage_def :
    quotientActionKernelEquivActionImage H A =
      QuotientGroup.quotientKerEquivRange (distribMulActionToIntLinearEquiv H A) := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.quotientActionKernelEquivActionImage` on the coset of
$h \in H$ yields `PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv` at $h$. -/
@[simp, grind =] theorem coe_quotientActionKernelEquivActionImage_mk (h : H) :
    (quotientActionKernelEquivActionImage H A (QuotientGroup.mk h) : A ≃ₗ[ℤ] A) =
      distribMulActionToIntLinearEquiv H A h := by
  rfl

/-- Applying the inverse of `PaperLib.SemilinearGroup.quotientActionKernelEquivActionImage` to the
action image element of $h \in H$ recovers `QuotientGroup.mk` at $h$. -/
@[simp, grind =] theorem quotientActionKernelEquivActionImage_symm_apply (h : H) :
    (quotientActionKernelEquivActionImage H A).symm
      ⟨distribMulActionToIntLinearEquiv H A h, ⟨h, rfl⟩⟩ = QuotientGroup.mk h :=
  (quotientActionKernelEquivActionImage H A).symm_apply_apply (QuotientGroup.mk h)

variable (H) in
/-- Given an additive equivalence $e : A \simeq_+ B$ with an abelian group $B$, the transported
action homomorphism $H \to* (B \simeq_{\mathbb{Z}} B)$ sending $h \in H$ to
$x \mapsto e(h \cdot e^{-1}(x))$. -/
def actionHomOfEquiv {B : Type*} [AddCommGroup B] (e : A ≃+ B) : H →* (B ≃ₗ[ℤ] B) :=
  (addEquivAutCongr e).toMonoidHom.comp (distribMulActionToIntLinearEquiv H A)

/-- Definitional unfolding of `PaperLib.SemilinearGroup.actionHomOfEquiv`. -/
lemma actionHomOfEquiv_def {B : Type*} [AddCommGroup B] (e : A ≃+ B) :
    actionHomOfEquiv H e =
      (addEquivAutCongr e).toMonoidHom.comp (distribMulActionToIntLinearEquiv H A) := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.actionHomOfEquiv` at $(e, h)$ on $x \in B$ yields
$e(h \cdot e^{-1}(x))$. -/
@[simp, grind =] theorem actionHomOfEquiv_apply {B : Type*} [AddCommGroup B] (e : A ≃+ B) (h : H)
    (x : B) :
    actionHomOfEquiv H e h x = e (h • e.symm x) := by
  simp [actionHomOfEquiv_def]

/-- Evaluating the inverse of `PaperLib.SemilinearGroup.actionHomOfEquiv` at $(e, h)$ on $x \in B$
yields $e(h^{-1} \cdot e^{-1}(x))$. -/
@[simp, grind =] theorem actionHomOfEquiv_symm_apply {B : Type*} [AddCommGroup B] (e : A ≃+ B)
    (h : H) (x : B) :
    (actionHomOfEquiv H e h).symm x = e (h⁻¹ • e.symm x) := by
  change (actionHomOfEquiv H e h)⁻¹ x = _
  rw [← map_inv, actionHomOfEquiv_apply]

/-- Transporting the action homomorphism along the identity equivalence `AddEquiv.refl` recovers
`PaperLib.SemilinearGroup.distribMulActionToIntLinearEquiv`. -/
@[simp, grind =] theorem actionHomOfEquiv_refl :
    actionHomOfEquiv H (AddEquiv.refl A) = distribMulActionToIntLinearEquiv H A := by
  ext h a
  simp [actionHomOfEquiv_apply]

/-- Transporting the action homomorphism along a composite equivalence $e_1.\mathrm{trans}\;e_2$
equals composing `PaperLib.SemilinearGroup.actionHomOfEquiv` at $e_1$ with
`PaperLib.SemilinearGroup.addEquivAutCongr` at $e_2$. -/
theorem actionHomOfEquiv_trans {B C : Type*} [AddCommGroup B] [AddCommGroup C]
    (e₁ : A ≃+ B) (e₂ : B ≃+ C) :
    actionHomOfEquiv H (e₁.trans e₂) =
      (addEquivAutCongr e₂).toMonoidHom.comp (actionHomOfEquiv H e₁) := by
  ext h c
  simp [actionHomOfEquiv_apply, addEquivAutCongr_apply]

variable (H) in
/-- Given an additive equivalence $e : A \simeq_+ B$ with an abelian group $B$, the transported
action image $\overline{H}_e \le (B \simeq_{\mathbb{Z}} B)$ is the range of
`PaperLib.SemilinearGroup.actionHomOfEquiv`. -/
def actionImageOfEquiv {B : Type*} [AddCommGroup B] (e : A ≃+ B) : Subgroup (B ≃ₗ[ℤ] B) :=
  (actionHomOfEquiv H e).range

/-- Definitional unfolding of `PaperLib.SemilinearGroup.actionImageOfEquiv`. -/
lemma actionImageOfEquiv_def {B : Type*} [AddCommGroup B] (e : A ≃+ B) :
    actionImageOfEquiv H e = (actionHomOfEquiv H e).range := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.actionImageOfEquiv` $H\ e$ holds if and only if $g$
lies in the range of `PaperLib.SemilinearGroup.actionHomOfEquiv` $H\ e$. -/
theorem mem_actionImageOfEquiv_iff {B : Type*} [AddCommGroup B] (e : A ≃+ B)
    {g : B ≃ₗ[ℤ] B} :
    g ∈ actionImageOfEquiv H e ↔ ∃ h : H, actionHomOfEquiv H e h = g :=
  MonoidHom.mem_range

/-- Transporting the action image along the identity equivalence `AddEquiv.refl` recovers
`PaperLib.SemilinearGroup.actionImage` $H\ A$. -/
@[simp, grind =] theorem actionImageOfEquiv_refl :
    actionImageOfEquiv H (AddEquiv.refl A) = actionImage H A := by
  rw [actionImageOfEquiv_def, actionHomOfEquiv_refl, actionImage_def]

/-- When $H$ is finite, the transported action image `PaperLib.SemilinearGroup.actionImageOfEquiv`
is finite. -/
instance instFiniteActionImageOfEquiv [Finite H] {B : Type*} [AddCommGroup B] (e : A ≃+ B) :
    Finite (actionImageOfEquiv H e) :=
  Finite.of_surjective _ (actionHomOfEquiv H e).rangeRestrict_surjective

/-- The canonical group isomorphism $\overline{H} \simeq* \overline{H}_e$ between
`PaperLib.SemilinearGroup.actionImage` and `PaperLib.SemilinearGroup.actionImageOfEquiv` induced by
`PaperLib.SemilinearGroup.addEquivAutCongr` at $e$. -/
def actionImageEquivOfEquiv {B : Type*} [AddCommGroup B] (e : A ≃+ B) :
    actionImage H A ≃* actionImageOfEquiv H e :=
  ((addEquivAutCongr e).subgroupMap (actionImage H A)).trans
    (MulEquiv.subgroupCongr (by
      rw [actionImageOfEquiv_def, actionHomOfEquiv_def, MonoidHom.range_comp, actionImage_def]
      rfl))

/-- Definitional unfolding of `PaperLib.SemilinearGroup.actionImageEquivOfEquiv`. -/
lemma actionImageEquivOfEquiv_def {B : Type*} [AddCommGroup B] (e : A ≃+ B) :
    actionImageEquivOfEquiv (H := H) e =
      ((addEquivAutCongr e).subgroupMap (actionImage H A)).trans
        (MulEquiv.subgroupCongr (by
          rw [actionImageOfEquiv_def, actionHomOfEquiv_def, MonoidHom.range_comp, actionImage_def]
          rfl)) := by
  rfl

/-- Coercing `PaperLib.SemilinearGroup.actionImageEquivOfEquiv` at $e$ and $g$ to
$B \simeq_{\mathbb{Z}} B$ applies `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$ to $g$. -/
@[simp, grind =] theorem coe_actionImageEquivOfEquiv_apply {B : Type*} [AddCommGroup B]
    (e : A ≃+ B) (g : actionImage H A) :
    (actionImageEquivOfEquiv e g : B ≃ₗ[ℤ] B) = addEquivAutCongr e g.1 := by
  rfl

/-- Coercing the inverse of `PaperLib.SemilinearGroup.actionImageEquivOfEquiv` at $e$ and $g$ to
$A \simeq_{\mathbb{Z}} A$ applies the inverse of `PaperLib.SemilinearGroup.addEquivAutCongr` at $e$
to $g$. -/
@[simp, grind =] theorem coe_actionImageEquivOfEquiv_symm_apply {B : Type*} [AddCommGroup B]
    (e : A ≃+ B) (g : actionImageOfEquiv H e) :
    ((actionImageEquivOfEquiv e).symm g : A ≃ₗ[ℤ] A) = (addEquivAutCongr e).symm g.1 := by
  rfl

/-- For a subgroup $D \le \mathrm{actionImage}(H, A)$, its image in $A \simeq_{\mathbb{Z}} A$ under
the subtype inclusion. -/
def actionImageSubgroup (D : Subgroup (actionImage H A)) : Subgroup (A ≃ₗ[ℤ] A) :=
  D.map (actionImage H A).subtype

/-- Definitional unfolding of `PaperLib.SemilinearGroup.actionImageSubgroup`. -/
lemma actionImageSubgroup_def (D : Subgroup (actionImage H A)) :
    actionImageSubgroup D = D.map (actionImage H A).subtype := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.actionImageSubgroup` $D$ holds if and only if $g$ is
the underlying automorphism of some element of $D$. -/
theorem mem_actionImageSubgroup_iff {D : Subgroup (actionImage H A)}
    {g : A ≃ₗ[ℤ] A} :
    g ∈ actionImageSubgroup D ↔ ∃ h : actionImage H A, h ∈ D ∧ h.1 = g :=
  Subgroup.mem_map

/-- Lifting the trivial subgroup $\bot \le \mathrm{actionImage}(H, A)$ via
`PaperLib.SemilinearGroup.actionImageSubgroup` gives $\bot \le (A \simeq_{\mathbb{Z}} A)$. -/
@[simp, grind =] theorem actionImageSubgroup_bot :
    actionImageSubgroup (⊥ : Subgroup (actionImage H A)) = ⊥ :=
  Subgroup.map_bot _

/-- Lifting the full subgroup $\top \le \mathrm{actionImage}(H, A)$ via
`PaperLib.SemilinearGroup.actionImageSubgroup` gives `PaperLib.SemilinearGroup.actionImage`
$H\ A$. -/
@[simp, grind =] theorem actionImageSubgroup_top :
    actionImageSubgroup (⊤ : Subgroup (actionImage H A)) = actionImage H A := by
  ext g
  simp [mem_actionImageSubgroup_iff]

/-- Membership in the fixed additive subgroup of `PaperLib.SemilinearGroup.actionImageSubgroup` $D$
holds if and only if every element of $D$ fixes $a$. -/
theorem mem_fixedAddSubgroup_actionImageSubgroup_iff {D : Subgroup (actionImage H A)} {a : A} :
    a ∈ fixedAddSubgroup (actionImageSubgroup D) ↔ ∀ g ∈ D, (g : A ≃ₗ[ℤ] A) a = a := by
  simp only [mem_fixedAddSubgroup_iff, mem_actionImageSubgroup_iff]
  refine ⟨fun h g hg ↦ h (g : A ≃ₗ[ℤ] A) ⟨g, hg, rfl⟩, ?_⟩
  rintro h _ ⟨g, hg, rfl⟩
  exact h g hg

/-- Conjugating a subgroup $D \le \mathrm{actionImage}(H, A)$ by $g \in \mathrm{actionImage}(H, A)$
maps its fixed additive subgroup by $g$. -/
theorem fixedAddSubgroup_actionImageSubgroup_map_conj (g : actionImage H A)
    (D : Subgroup (actionImage H A)) :
    fixedAddSubgroup (actionImageSubgroup (D.map (MulAut.conj g).toMonoidHom)) =
      (fixedAddSubgroup (actionImageSubgroup D)).map (g : A ≃ₗ[ℤ] A).toAddEquiv.toAddMonoidHom := by
  have hmap : actionImageSubgroup (D.map (MulAut.conj g).toMonoidHom) =
      (actionImageSubgroup D).map (MulAut.conj (g : A ≃ₗ[ℤ] A)).toMonoidHom := by
    rw [actionImageSubgroup_def, actionImageSubgroup_def, Subgroup.map_map, Subgroup.map_map]
    rfl
  rw [hmap, fixedAddSubgroup_map_conj]

end ActionHomKernelAndImage

section SemilinearActionVia

section DefAndEquiv

variable {H A : Type*} [Group H] [AddCommGroup A] [DistribMulAction H A]

variable (H A) in
/-- A group $H$ acting distributively on an abelian group $A$ acts semilinearly via an additive
equivalence $e : A \simeq_+ R$ with a ring $R$ if its action image $\overline{H}$ in
$A \simeq_{\mathbb{Z}} A$ is contained in `PaperLib.SemilinearGroup.semilinearGroupOfEquiv` at
$e$. -/
def IsSemilinearActionVia {R : Type*} [Ring R] (e : A ≃+ R) : Prop :=
  actionImage H A ≤ semilinearGroupOfEquiv e

/-- Definitional unfolding of `PaperLib.SemilinearGroup.IsSemilinearActionVia`. -/
lemma isSemilinearActionVia_def {R : Type*} [Ring R] (e : A ≃+ R) :
    IsSemilinearActionVia H A e = (actionImage H A ≤ semilinearGroupOfEquiv e) := by
  rfl

/-- Characterization of `PaperLib.SemilinearGroup.IsSemilinearActionVia`: the action image
$\overline{H}$ is contained in `PaperLib.SemilinearGroup.semilinearGroupOfEquiv` $e$. -/
theorem isSemilinearActionVia_iff {R : Type*} [Ring R] (e : A ≃+ R) :
    IsSemilinearActionVia H A e ↔ actionImage H A ≤ semilinearGroupOfEquiv e :=
  Iff.rfl

/-- `PaperLib.SemilinearGroup.IsSemilinearActionVia` holds for $(H, A, e)$ if and only if the
transported action image `PaperLib.SemilinearGroup.actionImageOfEquiv` in $R \simeq_{\mathbb{Z}} R$
lies in $\Gamma(R)$. -/
theorem isSemilinearActionVia_iff_actionImageOfEquiv_le {R : Type*} [Ring R] (e : A ≃+ R) :
    IsSemilinearActionVia H A e ↔ actionImageOfEquiv H e ≤ semilinearGroup R := by
  rw [isSemilinearActionVia_iff, actionImageOfEquiv_def, actionHomOfEquiv_def,
    MonoidHom.range_comp, semilinearGroupOfEquiv_def, ← Subgroup.map_le_iff_le_comap,
    actionImage_def]

end DefAndEquiv

/-- Forward transfer of `PaperLib.SemilinearGroup.IsSemilinearActionVia` along group and additive
isomorphisms intertwining two distributive group actions. -/
theorem IsSemilinearActionVia.of_equiv {H₁ A₁ H₂ A₂ R : Type*}
    [Group H₁] [AddCommGroup A₁] [DistribMulAction H₁ A₁]
    [Group H₂] [AddCommGroup A₂] [DistribMulAction H₂ A₂] [Ring R]
    (eH : H₁ ≃* H₂) (eA : A₁ ≃+ A₂) (heq : ∀ (h : H₁) (a : A₁), eA (h • a) = eH h • eA a)
    {e : A₂ ≃+ R} (h1 : IsSemilinearActionVia H₁ A₁ (eA.trans e)) :
    IsSemilinearActionVia H₂ A₂ e := by
  rw [isSemilinearActionVia_iff_actionImageOfEquiv_le] at h1 ⊢
  rintro _ ⟨h₂, rfl⟩
  refine h1 ⟨eH.symm h₂, ?_⟩
  ext r
  rw [actionHomOfEquiv_apply, actionHomOfEquiv_apply, AddEquiv.trans_apply,
    AddEquiv.symm_trans_apply, heq, eH.apply_symm_apply, eA.apply_symm_apply]

/-- Equivalence invariance of `PaperLib.SemilinearGroup.IsSemilinearActionVia` along group and
additive isomorphisms intertwining two distributive group actions. -/
theorem isSemilinearActionVia_trans_iff {H₁ A₁ H₂ A₂ R : Type*}
    [Group H₁] [AddCommGroup A₁] [DistribMulAction H₁ A₁]
    [Group H₂] [AddCommGroup A₂] [DistribMulAction H₂ A₂] [Ring R]
    (eH : H₁ ≃* H₂) (eA : A₁ ≃+ A₂) (heq : ∀ (h : H₁) (a : A₁), eA (h • a) = eH h • eA a)
    (e : A₂ ≃+ R) :
    IsSemilinearActionVia H₁ A₁ (eA.trans e) ↔ IsSemilinearActionVia H₂ A₂ e := by
  refine ⟨fun h1 ↦ h1.of_equiv eH eA heq, fun h2 ↦ ?_⟩
  have he_eq : eA.symm.trans (eA.trans e) = e := by
    ext x
    simp
  have h2' : IsSemilinearActionVia H₂ A₂ (eA.symm.trans (eA.trans e)) := he_eq.symm ▸ h2
  refine h2'.of_equiv eH.symm eA.symm fun h₂ a₂ ↦ ?_
  apply eA.injective
  rw [eA.apply_symm_apply, heq, eH.apply_symm_apply, eA.apply_symm_apply]

/-- The multiplicative action of $(\mathbb{Z}/3\mathbb{Z})^\times$ on $\mathbb{Z}/3\mathbb{Z}$ is
semilinear via the identity equivalence. -/
theorem isSemilinearActionVia_zmod_three :
    IsSemilinearActionVia (ZMod 3)ˣ (ZMod 3) (AddEquiv.refl (ZMod 3)) := by
  rw [isSemilinearActionVia_iff_actionImageOfEquiv_le]
  rintro _ ⟨u, rfl⟩
  refine semilinearMulSubgroup_le_semilinearGroup (mem_semilinearMulSubgroup_iff.mpr ⟨u, ?_⟩)
  ext x
  simp [semilinearMulHom_apply, Units.smul_def]

/-- The action of the full additive automorphism group of $\mathrm{GF}(3^2)$ on $\mathrm{GF}(3^2)$
is not semilinear via the identity equivalence, because $|\Gamma(\mathrm{GF}(3^2))| = 16$ is not
divisible by $3$ whereas $\mathrm{GF}(3^2)$ admits an additive automorphism of order $3$. -/
theorem not_isSemilinearActionVia_galoisField_three_two :
    ¬ IsSemilinearActionVia (GaloisField 3 2 ≃ₗ[ℤ] GaloisField 3 2) (GaloisField 3 2)
        (AddEquiv.refl (GaloisField 3 2)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hsemi
  rw [isSemilinearActionVia_iff_actionImageOfEquiv_le] at hsemi
  have hfinrank : Module.finrank (ZMod 3) (GaloisField 3 2) = 2 :=
    GaloisField.finrank 3 (by decide)
  have hcard_semi : Nat.card (semilinearGroup (GaloisField 3 2)) = 16 := by
    rw [card_semilinearGroup 3, hfinrank]
    decide
  let eV : (Fin 2 → ZMod 3) ≃ₗ[ZMod 3] GaloisField 3 2 :=
    LinearEquiv.ofFinrankEq (Fin 2 → ZMod 3) (GaloisField 3 2) (by simp [hfinrank])
  let shear : (Fin 2 → ZMod 3) ≃+ (Fin 2 → ZMod 3) :=
    { toFun := fun v i ↦ if i = 0 then v 0 + v 1 else v 1
      invFun := fun v i ↦ if i = 0 then v 0 - v 1 else v 1
      left_inv := fun v ↦ by ext i; fin_cases i <;> simp
      right_inv := fun v ↦ by ext i; fin_cases i <;> simp
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [add_add_add_comm] }
  let g : GaloisField 3 2 ≃ₗ[ℤ] GaloisField 3 2 :=
    (eV.toAddEquiv.symm.trans (shear.trans eV.toAddEquiv)).toIntLinearEquiv
  have hg_ne1 : g ≠ 1 := fun hg1 ↦ by
    have h1 := DFunLike.congr_fun hg1 (eV (fun i ↦ if i = 0 then 0 else 1))
    have h2 : eV (shear (fun i ↦ if i = 0 then 0 else 1)) =
        eV (fun i ↦ if i = 0 then 0 else 1) := by simpa [g] using h1
    have h3 := congr_fun (eV.injective h2) 0
    simp [shear] at h3
  have hg_pow3 : g ^ 3 = 1 := by
    ext x
    have hshear3 : ∀ v : Fin 2 → ZMod 3, shear (shear (shear v)) = v := fun v ↦ by
      ext i
      fin_cases i
      · simp only [shear, AddEquiv.coe_mk, Equiv.coe_fn_mk, ↓reduceIte, Fin.isValue,
          Fin.one_eq_zero_iff]
        have h30 : (3 : ZMod 3) = 0 := rfl
        calc v 0 + v 1 + v 1 + v 1 = v 0 + (3 : ZMod 3) * v 1 := by ring
          _ = v 0 := by rw [h30, zero_mul, add_zero]
      · rfl
    simpa [g, pow_succ] using congrArg eV (hshear3 (eV.symm x))
  let g' : semilinearGroup (GaloisField 3 2) :=
    ⟨g, hsemi ⟨g, by ext x; simp⟩⟩
  have hg'_ne1 : g' ≠ 1 := fun h ↦ hg_ne1 (congrArg Subtype.val h)
  have hord3 : orderOf g' = 3 := ((Nat.dvd_prime (by decide)).mp
    (orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext hg_pow3))).resolve_left
    (mt orderOf_eq_one_iff.mp hg'_ne1)
  have : Fintype (semilinearGroup (GaloisField 3 2)) :=
    Fintype.ofFinite (semilinearGroup (GaloisField 3 2))
  have hdvd16 : orderOf g' ∣ Nat.card (semilinearGroup (GaloisField 3 2)) := by
    rw [Nat.card_eq_fintype_card]
    exact orderOf_dvd_card
  rw [hord3, hcard_semi] at hdvd16
  omega

end SemilinearActionVia

section IrreducibleAddSubgroupAction

/-- A group $G$ acting distributively on an abelian group $A$ acts irreducibly on additive
subgroups of $A$ if every $G$-invariant additive subgroup $B \le A$ satisfies $B = \bot$ or
$B = \top$. Note that nontriviality of $A$ is not built into this predicate and is assumed
separately where needed. -/
def IsIrreducibleAddSubgroupAction (G A : Type*) [Group G] [AddCommGroup A]
    [DistribMulAction G A] : Prop :=
  ∀ B : AddSubgroup A, (∀ (g : G), ∀ b ∈ B, g • b ∈ B) → B = ⊥ ∨ B = ⊤

/-- Definitional unfolding of `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction`. -/
lemma isIrreducibleAddSubgroupAction_def (G A : Type*) [Group G] [AddCommGroup A]
    [DistribMulAction G A] :
    IsIrreducibleAddSubgroupAction G A =
      (∀ B : AddSubgroup A, (∀ (g : G), ∀ b ∈ B, g • b ∈ B) → B = ⊥ ∨ B = ⊤) := by
  rfl

/-- Characterization of `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction`: every
$G$-invariant additive subgroup of $A$ is either $\bot$ or $\top$. -/
theorem isIrreducibleAddSubgroupAction_iff (G A : Type*) [Group G]
    [AddCommGroup A] [DistribMulAction G A] :
    IsIrreducibleAddSubgroupAction G A ↔
      ∀ B : AddSubgroup A, (∀ (g : G), ∀ b ∈ B, g • b ∈ B) → B = ⊥ ∨ B = ⊤ :=
  Iff.rfl

/-- Forward transfer of `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction` along group and
additive isomorphisms intertwining two distributive group actions. -/
theorem IsIrreducibleAddSubgroupAction.of_equiv {G₁ A₁ G₂ A₂ : Type*}
    [Group G₁] [AddCommGroup A₁] [DistribMulAction G₁ A₁]
    [Group G₂] [AddCommGroup A₂] [DistribMulAction G₂ A₂]
    (eG : G₁ ≃* G₂) (eA : A₁ ≃+ A₂) (heq : ∀ (g : G₁) (a : A₁), eA (g • a) = eG g • eA a)
    (h1 : IsIrreducibleAddSubgroupAction G₁ A₁) :
    IsIrreducibleAddSubgroupAction G₂ A₂ := by
  intro B hB
  have hpre :
      ∀ (g : G₁), ∀ a ∈ B.comap eA.toAddMonoidHom, g • a ∈ B.comap eA.toAddMonoidHom := by
    intro g a ha
    rw [AddSubgroup.mem_comap, AddEquiv.coe_toAddMonoidHom, heq]
    exact hB (eG g) (eA a) ha
  rcases h1 (B.comap eA.toAddMonoidHom) hpre with hbot | htop
  · left
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    have hx0 : eA.symm x ∈ B.comap eA.toAddMonoidHom := by simpa using hx
    rw [hbot, AddSubgroup.mem_bot] at hx0
    simpa using congrArg eA hx0
  · right
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hxtop : eA.symm x ∈ B.comap eA.toAddMonoidHom := htop ▸ AddSubgroup.mem_top _
    simpa using hxtop

/-- Equivalence invariance of `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction` along group
and additive isomorphisms intertwining two distributive group actions. -/
theorem isIrreducibleAddSubgroupAction_congr {G₁ A₁ G₂ A₂ : Type*}
    [Group G₁] [AddCommGroup A₁] [DistribMulAction G₁ A₁]
    [Group G₂] [AddCommGroup A₂] [DistribMulAction G₂ A₂]
    (eG : G₁ ≃* G₂) (eA : A₁ ≃+ A₂) (heq : ∀ (g : G₁) (a : A₁), eA (g • a) = eG g • eA a) :
    IsIrreducibleAddSubgroupAction G₁ A₁ ↔ IsIrreducibleAddSubgroupAction G₂ A₂ := by
  refine ⟨fun h1 ↦ h1.of_equiv eG eA heq, fun h2 ↦ h2.of_equiv eG.symm eA.symm fun g₂ a₂ ↦ ?_⟩
  apply eA.injective
  rw [eA.apply_symm_apply, heq, eG.apply_symm_apply, eA.apply_symm_apply]

/-- A group $G$ acts irreducibly on additive subgroups of $A$ if and only if its action image
`PaperLib.SemilinearGroup.actionImage` $G\ A$ acts irreducibly on additive subgroups of $A$. -/
theorem isIrreducibleAddSubgroupAction_actionImage_iff (G A : Type*) [Group G] [AddCommGroup A]
    [DistribMulAction G A] :
    IsIrreducibleAddSubgroupAction (actionImage G A) A ↔ IsIrreducibleAddSubgroupAction G A := by
  simp only [isIrreducibleAddSubgroupAction_iff]
  refine ⟨fun h B hB ↦ h B fun g b hb ↦ ?_, fun h B hB ↦ h B fun g b hb ↦ ?_⟩
  · obtain ⟨x, hx⟩ := g.2
    change (g : A ≃ₗ[ℤ] A) b ∈ B
    rw [← hx, distribMulActionToIntLinearEquiv_apply]
    exact hB x b hb
  · exact hB ⟨distribMulActionToIntLinearEquiv G A g, ⟨g, rfl⟩⟩ b hb

/-- Over any division ring $F$, the multiplication subgroup $\Gamma_0(F)$ acts irreducibly on
additive subgroups of $F$. -/
theorem isIrreducibleAddSubgroupAction_semilinearMulSubgroup (F : Type*) [DivisionRing F] :
    IsIrreducibleAddSubgroupAction (semilinearMulSubgroup F) F := by
  intro B hB
  by_cases hbot : B = ⊥
  · exact Or.inl hbot
  · right
    refine eq_top_iff.mpr fun x _ ↦ ?_
    have hex : ∃ b ∈ B, b ≠ 0 := by
      by_contra! hall
      exact hbot (eq_bot_iff.mpr fun b hb ↦ AddSubgroup.mem_bot.mpr (hall b hb))
    obtain ⟨b, hbB, hb0⟩ := hex
    by_cases hx0 : x = 0
    · exact hx0 ▸ B.zero_mem
    · let u : Fˣ := Units.mk0 (x * b⁻¹) (mul_ne_zero hx0 (inv_ne_zero hb0))
      let g : semilinearMulSubgroup F :=
        ⟨semilinearMulHom F u, semilinearMulHom_mem_semilinearMulSubgroup u⟩
      have hgb : g • b = x := by
        change semilinearMulHom F u b = x
        rw [semilinearMulHom_apply]
        exact inv_mul_cancel_right₀ hb0 x
      exact hgb ▸ hB g b hbB

/-- The additive automorphism group of $\mathbb{Z}/4\mathbb{Z}$ does not act irreducibly on
additive subgroups of $\mathbb{Z}/4\mathbb{Z}$, since the proper nontrivial $2$-torsion subgroup
$\{0, 2\}$ is characteristic. -/
theorem not_isIrreducibleAddSubgroupAction_zmod_four :
    ¬ IsIrreducibleAddSubgroupAction (ZMod 4 ≃ₗ[ℤ] ZMod 4) (ZMod 4) := by
  intro hirred
  let B : AddSubgroup (ZMod 4) :=
    { carrier := {x : ZMod 4 | 2 • x = 0}
      add_mem' := fun {x y} hx hy ↦ by
        have hxy : 2 • (x + y) = 0 := by rw [smul_add, hx, hy, add_zero]
        exact hxy
      zero_mem' := smul_zero 2
      neg_mem' := fun {x} hx ↦ by
        have hnx : 2 • (-x) = 0 := by rw [smul_neg, hx, neg_zero]
        exact hnx }
  have hinv : ∀ (g : ZMod 4 ≃ₗ[ℤ] ZMod 4), ∀ b ∈ B, g • b ∈ B := fun g b hb ↦ by
    have hgb : 2 • (g b) = 0 := by rw [← map_nsmul, hb, map_zero]
    exact hgb
  rcases hirred B hinv with hbot | htop
  · have h2 : (2 : ZMod 4) ∈ B := by
      change 2 • (2 : ZMod 4) = 0
      decide
    rw [hbot, AddSubgroup.mem_bot] at h2
    exact absurd h2 (by decide)
  · have h1 : (1 : ZMod 4) ∈ B := htop ▸ AddSubgroup.mem_top 1
    have h1' : 2 • (1 : ZMod 4) = 0 := h1
    exact absurd h1' (by decide)

end IrreducibleAddSubgroupAction

section EnvelopingSubring

universe u

variable {H : Type*} {A : Type u} [Group H] [AddCommGroup A] [DistribMulAction H A]

/-- The generating set $\{(m : A \simeq_{\mathbb{Z}} A).\mathrm{toLinearMap} \mid m \in M\}$ in
$\mathrm{End}_{\mathbb{Z}}(A)$ for a subgroup $M \le \mathrm{actionImage}(H, A)$. -/
def envelopingGenSet (M : Subgroup (actionImage H A)) : Set (A →ₗ[ℤ] A) :=
  {f : A →ₗ[ℤ] A | ∃ m ∈ M, f = (m : A ≃ₗ[ℤ] A).toLinearMap}

/-- Definitional unfolding of `PaperLib.SemilinearGroup.envelopingGenSet`. -/
lemma envelopingGenSet_def (M : Subgroup (actionImage H A)) :
    envelopingGenSet M = {f : A →ₗ[ℤ] A | ∃ m ∈ M, f = (m : A ≃ₗ[ℤ] A).toLinearMap} := by
  rfl

/-- Membership in `PaperLib.SemilinearGroup.envelopingGenSet` $M$ holds if and only if $f$ is the
underlying $\mathbb{Z}$-linear endomorphism of some $m \in M$. -/
theorem mem_envelopingGenSet_iff {M : Subgroup (actionImage H A)}
    {f : A →ₗ[ℤ] A} :
    f ∈ envelopingGenSet M ↔ ∃ m ∈ M, f = (m.1 : A ≃ₗ[ℤ] A).toLinearMap :=
  Iff.rfl

/-- The enveloping subring $\mathbb{Z}[M] \le \mathrm{End}_{\mathbb{Z}}(A)$ generated by a subgroup
$M \le \mathrm{actionImage}(H, A)$. -/
def envelopingSubring (M : Subgroup (actionImage H A)) : Subring (A →ₗ[ℤ] A) :=
  Subring.closure (envelopingGenSet M)

/-- Definitional unfolding of `PaperLib.SemilinearGroup.envelopingSubring`. -/
lemma envelopingSubring_def (M : Subgroup (actionImage H A)) :
    envelopingSubring M = Subring.closure (envelopingGenSet M) := by
  rfl

/-- Every element $m \in M$ acts as a $\mathbb{Z}$-linear endomorphism belonging to
`PaperLib.SemilinearGroup.envelopingSubring` of $M$. -/
theorem toLinearMap_mem_envelopingSubring {M : Subgroup (actionImage H A)}
    {m : actionImage H A} (hm : m ∈ M) :
    (m : A ≃ₗ[ℤ] A).toLinearMap ∈ envelopingSubring M :=
  Subring.subset_closure ⟨m, hm, rfl⟩

/-- When $M \le \mathrm{actionImage}(H, A)$ is a commutative subgroup, any two elements of
`PaperLib.SemilinearGroup.envelopingSubring` of $M$ commute. -/
theorem mul_comm_of_mem_envelopingSubring (M : Subgroup (actionImage H A)) [IsMulCommutative M]
    {x y : A →ₗ[ℤ] A} (hx : x ∈ envelopingSubring M) (hy : y ∈ envelopingSubring M) :
    x * y = y * x := by
  have hle1 : envelopingSubring M ≤ Subring.centralizer (envelopingGenSet M) := by
    rw [envelopingSubring_def, Subring.closure_le]
    rintro f ⟨m₁, hm₁, rfl⟩
    rw [SetLike.mem_coe, Subring.mem_centralizer_iff]
    rintro g ⟨m₂, hm₂, rfl⟩
    have hcomm : (⟨m₂, hm₂⟩ : M) * ⟨m₁, hm₁⟩ = ⟨m₁, hm₁⟩ * ⟨m₂, hm₂⟩ :=
      IsMulCommutative.is_comm.comm (⟨m₂, hm₂⟩ : M) (⟨m₁, hm₁⟩ : M)
    have hval : (m₂ : A ≃ₗ[ℤ] A) * (m₁ : A ≃ₗ[ℤ] A) = (m₁ : A ≃ₗ[ℤ] A) * (m₂ : A ≃ₗ[ℤ] A) :=
      congrArg (fun z : M ↦ (z.1 : A ≃ₗ[ℤ] A)) hcomm
    ext a
    exact DFunLike.congr_fun hval a
  have hle2 : envelopingSubring M ≤
      Subring.centralizer (envelopingSubring M : Set (A →ₗ[ℤ] A)) := by
    rw [envelopingSubring_def, Subring.closure_le]
    intro f hf
    rw [SetLike.mem_coe, Subring.mem_centralizer_iff]
    exact fun g hg ↦ (Subring.mem_centralizer_iff.mp (hle1 hg) f hf).symm
  exact Subring.mem_centralizer_iff.mp (hle2 hy) x hx

/-- When $M \le \mathrm{actionImage}(H, A)$ is commutative,
`PaperLib.SemilinearGroup.envelopingSubring` of $M$ is a commutative ring. -/
instance instCommRingEnvelopingSubring (M : Subgroup (actionImage H A)) [IsMulCommutative M] :
    CommRing (envelopingSubring M) :=
  { (envelopingSubring M).toRing with
    mul_comm := fun a b ↦ Subtype.ext (mul_comm_of_mem_envelopingSubring M a.2 b.2) }

/-- When $A$ is finite, `PaperLib.SemilinearGroup.envelopingSubring` of $M$ is finite. -/
instance instFiniteEnvelopingSubring [Finite A] (M : Subgroup (actionImage H A)) :
    Finite (envelopingSubring M) :=
  have : Finite (A →ₗ[ℤ] A) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
  Subtype.finite

/-- If $M$ is commutative and `PaperLib.SemilinearGroup.IsIrreducibleAddSubgroupAction` holds for
$(M, A)$, then every nonzero element of `PaperLib.SemilinearGroup.envelopingSubring` of $M$ is an
injective endomorphism of $A$. -/
theorem injective_of_mem_envelopingSubring_of_ne_zero (M : Subgroup (actionImage H A))
    [IsMulCommutative M] (hM_irred : IsIrreducibleAddSubgroupAction M A)
    {r : envelopingSubring M} (hr : r ≠ 0) :
    Function.Injective r.1 := by
  have hker_inv :
      ∀ (m : M), ∀ b ∈ r.1.toAddMonoidHom.ker, m • b ∈ r.1.toAddMonoidHom.ker := by
    intro m b hb
    rw [AddMonoidHom.mem_ker] at hb ⊢
    have hm_mem : (m.1 : A ≃ₗ[ℤ] A).toLinearMap ∈ envelopingSubring M :=
      toLinearMap_mem_envelopingSubring m.2
    have h1 : r.1.toAddMonoidHom ((m.1 : A ≃ₗ[ℤ] A) b) =
        (m.1 : A ≃ₗ[ℤ] A) (r.1.toAddMonoidHom b) :=
      DFunLike.congr_fun (mul_comm_of_mem_envelopingSubring M r.2 hm_mem) b
    simpa [Subgroup.smul_def, LinearEquiv.smul_def, hb] using h1
  have hker_ne_top : r.1.toAddMonoidHom.ker ≠ ⊤ := fun htop ↦ hr <| Subtype.ext <|
    LinearMap.ext fun a ↦ AddMonoidHom.mem_ker.mp (htop ▸ AddSubgroup.mem_top a)
  exact (AddMonoidHom.ker_eq_bot_iff r.1.toAddMonoidHom).mp
    ((hM_irred r.1.toAddMonoidHom.ker hker_inv).resolve_right hker_ne_top)

/-- When $M \le \mathrm{actionImage}(H, A)$ is commutative and acts irreducibly on additive
subgroups of a nontrivial abelian group $A$, `PaperLib.SemilinearGroup.envelopingSubring` of $M$ is
an integral domain. -/
theorem isDomain_envelopingSubring [Nontrivial A] (M : Subgroup (actionImage H A))
    [IsMulCommutative M] (hM_irred : IsIrreducibleAddSubgroupAction M A) :
    IsDomain (envelopingSubring M) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A)
  have : Nontrivial (envelopingSubring M) :=
    ⟨⟨0, 1, fun h01 ↦ hv₀ (DFunLike.congr_fun (congrArg Subtype.val h01) v₀).symm⟩⟩
  have : NoZeroDivisors (envelopingSubring M) :=
    ⟨fun {a b} hab ↦ by
      by_contra! hne
      have hinj := injective_of_mem_envelopingSubring_of_ne_zero M hM_irred hne.1
      exact hne.2 <| Subtype.ext <| LinearMap.ext fun x ↦ hinj <|
        (DFunLike.congr_fun (congrArg Subtype.val hab) x).trans (map_zero a.1).symm⟩
  exact NoZeroDivisors.to_isDomain (envelopingSubring M)

/-- When $M \le \mathrm{actionImage}(H, A)$ is commutative and acts irreducibly on additive
subgroups of a nontrivial finite abelian group $A$, `PaperLib.SemilinearGroup.envelopingSubring` of
$M$ is a finite field. -/
@[instance_reducible] noncomputable def fieldEnvelopingSubring [Finite A] [Nontrivial A]
    (M : Subgroup (actionImage H A)) [IsMulCommutative M]
    (hM_irred : IsIrreducibleAddSubgroupAction M A) :
    Field (envelopingSubring M) :=
  have : Fintype (envelopingSubring M) := Fintype.ofFinite (envelopingSubring M)
  have : IsDomain (envelopingSubring M) := isDomain_envelopingSubring M hM_irred
  have : DecidableEq (envelopingSubring M) := Classical.decEq (envelopingSubring M)
  Fintype.fieldOfDomain (envelopingSubring M)

/-- The evaluation additive homomorphism $\mathbb{Z}[M] \to_+ A$ at an element $v_0 \in A$, sending
$r \in \mathrm{envelopingSubring}(M)$ to $r(v_0)$. -/
def envelopingSubringEvalAddHom (M : Subgroup (actionImage H A)) (v₀ : A) :
    envelopingSubring M →+ A where
  toFun r := r.1 v₀
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Definitional underlying function of `PaperLib.SemilinearGroup.envelopingSubringEvalAddHom`. -/
lemma envelopingSubringEvalAddHom_def (M : Subgroup (actionImage H A)) (v₀ : A) :
    (envelopingSubringEvalAddHom M v₀ : envelopingSubring M → A) = fun r ↦ r.1 v₀ := by
  rfl

/-- Evaluating `PaperLib.SemilinearGroup.envelopingSubringEvalAddHom` $M\ v_0$ on
$r \in \mathbb{Z}[M]$ yields $r(v_0)$. -/
@[simp, grind =] theorem envelopingSubringEvalAddHom_apply (M : Subgroup (actionImage H A))
    (v₀ : A) (r : envelopingSubring M) :
    envelopingSubringEvalAddHom M v₀ r = r.1 v₀ := by
  rfl

/-- When $M \le \mathrm{actionImage}(H, A)$ is commutative and acts irreducibly on additive
subgroups of $A$, the evaluation homomorphism `PaperLib.SemilinearGroup.envelopingSubringEvalAddHom`
at any nonzero $v_0 \in A \setminus \{0\}$ is bijective. -/
theorem envelopingSubringEvalAddHom_bijective (M : Subgroup (actionImage H A)) [IsMulCommutative M]
    (hM_irred : IsIrreducibleAddSubgroupAction M A) {v₀ : A} (hv₀ : v₀ ≠ 0) :
    Function.Bijective (envelopingSubringEvalAddHom M v₀) := by
  refine ⟨fun r s hrs ↦ ?_, ?_⟩
  · by_contra hne
    have hinj := injective_of_mem_envelopingSubring_of_ne_zero M hM_irred (sub_ne_zero.mpr hne)
    exact hv₀ (hinj ((sub_eq_zero.mpr hrs).trans (map_zero (r - s).1).symm))
  · have hev_range_inv : ∀ (m : M),
        ∀ b ∈ (envelopingSubringEvalAddHom M v₀).range,
          m • b ∈ (envelopingSubringEvalAddHom M v₀).range := by
      rintro m _ ⟨r, rfl⟩
      exact ⟨⟨(m.1 : A ≃ₗ[ℤ] A).toLinearMap, toLinearMap_mem_envelopingSubring m.2⟩ * r, rfl⟩
    have hev_range_ne_bot : (envelopingSubringEvalAddHom M v₀).range ≠ ⊥ := fun hbot ↦
      hv₀ (AddSubgroup.mem_bot.mp (hbot ▸ ⟨1, rfl⟩))
    exact AddMonoidHom.range_eq_top.mp
      ((hM_irred (envelopingSubringEvalAddHom M v₀).range hev_range_inv).resolve_left
        hev_range_ne_bot)

/-- The canonical additive equivalence $A \simeq_+ \mathrm{envelopingSubring}(M)$ inverse to
evaluation $r \mapsto r(v_0)$ at a nonzero element $v_0 \in A \setminus \{0\}$ when $M$ is
commutative and acts irreducibly on additive subgroups of $A$. -/
noncomputable def envelopingSubringEvalAddEquiv (M : Subgroup (actionImage H A))
    [IsMulCommutative M] (hM_irred : IsIrreducibleAddSubgroupAction M A)
    {v₀ : A} (hv₀ : v₀ ≠ 0) :
    A ≃+ envelopingSubring M :=
  (AddEquiv.ofBijective (envelopingSubringEvalAddHom M v₀)
    (envelopingSubringEvalAddHom_bijective M hM_irred hv₀)).symm

/-- Definitional unfolding of `PaperLib.SemilinearGroup.envelopingSubringEvalAddEquiv`. -/
lemma envelopingSubringEvalAddEquiv_def (M : Subgroup (actionImage H A))
    [IsMulCommutative M] (hM_irred : IsIrreducibleAddSubgroupAction M A)
    {v₀ : A} (hv₀ : v₀ ≠ 0) :
    envelopingSubringEvalAddEquiv M hM_irred hv₀ =
      (AddEquiv.ofBijective (envelopingSubringEvalAddHom M v₀)
        (envelopingSubringEvalAddHom_bijective M hM_irred hv₀)).symm := by
  rfl

/-- Applying the inverse of `PaperLib.SemilinearGroup.envelopingSubringEvalAddEquiv` to
$r \in \mathbb{Z}[M]$ evaluates $r(v_0)$. -/
@[simp, grind =] theorem envelopingSubringEvalAddEquiv_symm_apply (M : Subgroup (actionImage H A))
    [IsMulCommutative M] (hM_irred : IsIrreducibleAddSubgroupAction M A)
    {v₀ : A} (hv₀ : v₀ ≠ 0) (r : envelopingSubring M) :
    (envelopingSubringEvalAddEquiv M hM_irred hv₀).symm r = r.1 v₀ := by
  rfl

/-- Applying the endomorphism `PaperLib.SemilinearGroup.envelopingSubringEvalAddEquiv` at $a \in A$
to $v_0$ recovers $a$. -/
@[simp, grind =] theorem envelopingSubringEvalAddEquiv_apply_val_apply
    (M : Subgroup (actionImage H A)) [IsMulCommutative M]
    (hM_irred : IsIrreducibleAddSubgroupAction M A) {v₀ : A} (hv₀ : v₀ ≠ 0) (a : A) :
    (envelopingSubringEvalAddEquiv M hM_irred hv₀ a).1 v₀ = a :=
  (envelopingSubringEvalAddEquiv M hM_irred hv₀).symm_apply_apply a

/-- When $M \trianglelefteq \mathrm{actionImage}(H, A)$ is a normal commutative subgroup acting
irreducibly on additive subgroups of a nontrivial finite abelian group $A$ and
$v_0 \in A \setminus \{0\}$, the action of $H$ on $A$ is semilinear via
`PaperLib.SemilinearGroup.envelopingSubringEvalAddEquiv` at $(M, v_0)$ over the finite field
`PaperLib.SemilinearGroup.envelopingSubring` of $M$. -/
theorem isSemilinearActionVia_envelopingSubringEvalAddEquiv
    [Finite A] [Nontrivial A] (M : Subgroup (actionImage H A)) [M.Normal] [IsMulCommutative M]
    (hM_irred : IsIrreducibleAddSubgroupAction M A) {v₀ : A} (hv₀ : v₀ ≠ 0) :
    IsSemilinearActionVia H A (envelopingSubringEvalAddEquiv M hM_irred hv₀) := by
  let : Field (envelopingSubring M) := fieldEnvelopingSubring M hM_irred
  let e : A ≃+ envelopingSubring M := envelopingSubringEvalAddEquiv M hM_irred hv₀
  let conjEnd (g : actionImage H A) : (A →ₗ[ℤ] A) →+* (A →ₗ[ℤ] A) :=
    { toFun := fun f ↦
        (g : A ≃ₗ[ℤ] A).toLinearMap * f * ((g⁻¹ : actionImage H A) : A ≃ₗ[ℤ] A).toLinearMap
      map_one' := by ext a; simp
      map_mul' := fun _ _ ↦ by ext a; simp
      map_zero' := by ext a; simp
      map_add' := fun _ _ ↦ by ext a; simp [map_add] }
  have hconj_mem : ∀ (g : actionImage H A) (r : envelopingSubring M),
      conjEnd g r.1 ∈ envelopingSubring M := fun g r ↦ by
    have hle : (envelopingSubring M).map (conjEnd g) ≤ envelopingSubring M := by
      rw [Subring.map_le_iff_le_comap, envelopingSubring_def, Subring.closure_le]
      rintro _ ⟨m, hm, rfl⟩
      exact Subring.subset_closure ⟨g * m * g⁻¹, ‹M.Normal›.conj_mem m hm g, by ext a; rfl⟩
    exact hle ⟨r.1, r.2, rfl⟩
  let σOf (g : actionImage H A) : RingAut (envelopingSubring M) :=
    { toFun := fun r ↦ ⟨conjEnd g r.1, hconj_mem g r⟩
      invFun := fun r ↦ ⟨conjEnd g⁻¹ r.1, hconj_mem g⁻¹ r⟩
      left_inv := fun r ↦ by ext a; simp [conjEnd]
      right_inv := fun r ↦ by ext a; simp [conjEnd]
      map_mul' := fun r s ↦ Subtype.ext (map_mul (conjEnd g) r.1 s.1)
      map_add' := fun r s ↦ Subtype.ext (map_add (conjEnd g) r.1 s.1) }
  rw [isSemilinearActionVia_iff]
  intro g hg
  let g' : actionImage H A := ⟨g, hg⟩
  have hag_ne : e (g v₀) ≠ 0 :=
    AddEquivClass.map_ne_zero_iff.mpr (AddEquivClass.map_ne_zero_iff.mpr hv₀)
  let ag : (envelopingSubring M)ˣ := Units.mk0 (e (g v₀)) hag_ne
  rw [mem_semilinearGroupOfEquiv_iff, mem_semilinearGroup_iff]
  refine ⟨⟨ag, σOf g'⟩, LinearEquiv.ext fun r ↦ ?_⟩
  apply e.symm.injective
  rw [semilinearHom_apply, addEquivAutCongr_apply, e.symm_apply_apply,
    mul_comm (ag : envelopingSubring M) (σOf g' r)]
  have hag_v₀ : (ag : envelopingSubring M).1 v₀ = g v₀ :=
    envelopingSubringEvalAddEquiv_apply_val_apply M hM_irred hv₀ (g v₀)
  change (σOf g' r).1 ((ag : envelopingSubring M).1 v₀) = g (r.1 v₀)
  rw [hag_v₀]
  simp [g', σOf, conjEnd]

/-- When $M \le \mathrm{actionImage}(H, A)$ is a commutative subgroup acting irreducibly on
additive subgroups of $A$ and $v_0 \in A \setminus \{0\}$, the image
`PaperLib.SemilinearGroup.actionImageSubgroup` of $M$ is contained in the transported multiplication
subgroup $\Gamma_0(A, e)$ for `PaperLib.SemilinearGroup.envelopingSubringEvalAddEquiv`. -/
theorem actionImageSubgroup_le_semilinearMulSubgroupOfEquiv
    (M : Subgroup (actionImage H A)) [IsMulCommutative M]
    (hM_irred : IsIrreducibleAddSubgroupAction M A) {v₀ : A} (hv₀ : v₀ ≠ 0) :
    actionImageSubgroup M ≤
      semilinearMulSubgroupOfEquiv (envelopingSubringEvalAddEquiv M hM_irred hv₀) := by
  let e : A ≃+ envelopingSubring M := envelopingSubringEvalAddEquiv M hM_irred hv₀
  rintro _ ⟨m, hmM, rfl⟩
  let um : (envelopingSubring M)ˣ :=
    { val := ⟨(m : A ≃ₗ[ℤ] A).toLinearMap, toLinearMap_mem_envelopingSubring hmM⟩
      inv := ⟨((m⁻¹ : actionImage H A) : A ≃ₗ[ℤ] A).toLinearMap,
        toLinearMap_mem_envelopingSubring (M.inv_mem hmM)⟩
      val_inv := by ext a; simp
      inv_val := by ext a; simp }
  rw [mem_semilinearMulSubgroupOfEquiv_iff, mem_semilinearMulSubgroup_iff]
  refine ⟨um, LinearEquiv.ext fun r ↦ ?_⟩
  rw [semilinearMulHom_apply, addEquivAutCongr_apply]
  exact e.symm.injective (by rw [e.symm_apply_apply]; rfl)

/-- If $M \trianglelefteq \overline{H}$ is a normal commutative subgroup of
$\overline{H} = \mathrm{actionImage}(H, A)$ acting irreducibly on additive subgroups of a
nontrivial finite abelian group $A$, then there exist a finite field $F$ (in the same universe as
$A$) and an additive equivalence $e : A \simeq_+ F$ such that
`PaperLib.SemilinearGroup.IsSemilinearActionVia` holds for $(H, A, e)$ and
`PaperLib.SemilinearGroup.actionImageSubgroup` $M$ lies in $\Gamma_0(A, e)$. -/
theorem exists_isSemilinearActionVia_of_normal_abelian_irreducible
    [Finite A] [Nontrivial A] (M : Subgroup (actionImage H A)) [M.Normal] [IsMulCommutative M]
    (hM_irred : IsIrreducibleAddSubgroupAction M A) :
    ∃ (F : Type u) (instF : Field F) (e : A ≃+ F),
      Finite F ∧
        @IsSemilinearActionVia H A _ _ _ F instF.toRing e ∧
        actionImageSubgroup M ≤ semilinearMulSubgroupOfEquiv e := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A)
  let instF : Field (envelopingSubring M) := fieldEnvelopingSubring M hM_irred
  exact ⟨envelopingSubring M, instF,
    envelopingSubringEvalAddEquiv M hM_irred hv₀, inferInstance,
    isSemilinearActionVia_envelopingSubringEvalAddEquiv M hM_irred hv₀,
    actionImageSubgroup_le_semilinearMulSubgroupOfEquiv M hM_irred hv₀⟩

end EnvelopingSubring

end PaperLib.SemilinearGroup
