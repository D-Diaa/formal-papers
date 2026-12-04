module

public import PaperLib.GroupTheory.Semigroup.SemigroupAct.MoritaContext

/-!
# Firm Semigroups in Morita Theory, Tensor Base-Change, and Talwar's Theorem

Foundational theory connecting firm semigroups, act tensor base-change, and Morita contexts,
following Talwar (1996), Laan–Márki–Reimaa (2018), and Laan–Reimaa (2019).

## Main definitions

- `PaperLib.Semigroup.LeftActPullback`, `PaperLib.Semigroup.RightActPullback`,
  `PaperLib.Semigroup.LeftActPullback.equiv`, `PaperLib.Semigroup.RightActPullback.equiv`:
  pulling back a left or right semigroup action along a semigroup homomorphism
  $f : R \to_{\mathrm{n}*} S$.
- `PaperLib.Semigroup.ActTensor.equivOfMulHom`, `PaperLib.Semigroup.ActTensor.equivActTensorSelf`:
  tensor base-change $A \otimes_R B \simeq A \otimes_S B$ along a surjective homomorphism
  $f : R \to_{\mathrm{n}*} S$, and $A \otimes_{S \otimes_S S} B \simeq A \otimes_S B$ for any
  factorizable semigroup $S$.
- `PaperLib.Semigroup.BiactPairing.compMulHom`,
  `PaperLib.Semigroup.MoritaSemigroup.mulEquivCompMulHom`,
  `PaperLib.Semigroup.MoritaSemigroup.mulEquivBaseChangeSelf`: base-change semigroup isomorphism
  $\mathcal{M}(R; P, Q; \beta) \simeq^* \mathcal{M}(S; P, Q; f \circ \beta)$ along a surjective
  homomorphism $f : R \to_{\mathrm{n}*} S$, specializing to $f = \mu_S : S \otimes_S S \to S$.
- `PaperLib.Semigroup.ActTensor.moritaPairingSelf`,
  `PaperLib.Semigroup.ActTensor.moritaPairingSelfLeftMulEquiv`: canonical Morita context
  connecting $S$ with $S \otimes_S S$ and isomorphism of its left Morita semigroup with
  $S \otimes_S S$.
- `PaperLib.Semigroup.MoritaPairing.thetaMulEquivOfIsFirm`,
  `PaperLib.Semigroup.MoritaPairing.phiMulEquivOfIsFirm`: Morita semigroup isomorphisms induced by
  context maps out of firm semigroups.

## Main results

- `PaperLib.Semigroup.LeftActPullback.isLeftUnitary_iff_of_surjective`,
  `PaperLib.Semigroup.RightActPullback.isRightUnitary_iff_of_surjective`,
  `PaperLib.Semigroup.MoritaSemigroup.isUnitary_compMulHom_iff`: preservation and reflection of
  unitarity under pullback and base-change.
- `PaperLib.Semigroup.IsFactorizable.isLeftFirm_actTensorSelf`,
  `PaperLib.Semigroup.IsFactorizable.isRightFirm_actTensorSelf`,
  `PaperLib.Semigroup.IsFactorizable.stronglyMoritaEquiv_actTensorSelf`,
  `PaperLib.Semigroup.ActTensor.moritaPairingSelf_thetaHom_comp`: Laan–Reimaa (2019, Theorem 2.6
  and Proposition 4.7): for any factorizable semigroup $S$, $S \otimes_S S$ is left and right
  $S$-firm, and $S$ is strongly Morita equivalent to $S \otimes_S S$ via a unitary surjective
  Morita context intertwining `thetaHom` with $\mu_S : S \otimes_S S \to S$.
- `PaperLib.Semigroup.MoritaSemigroup.stronglyMoritaEquiv_of_isUnitary`,
  `PaperLib.Semigroup.MoritaSemigroup.stronglyMoritaEquiv_of_isFactorizable`: Talwar (1996,
  Theorem 5): every surjectively defined Morita semigroup over $S$ is strongly Morita equivalent to
  $S$ when either it is unitary or both $S$ and $\mathcal{M}(S; P, Q; \beta)$ are factorizable.
- `PaperLib.Semigroup.MoritaPairing.bijective_theta_of_isFirm`,
  `PaperLib.Semigroup.MoritaPairing.bijective_phi_of_isFirm`,
  `PaperLib.Semigroup.MoritaPairing.bijective_of_isFirm`,
  `PaperLib.Semigroup.StronglyMoritaEquiv.exists_bijective_context_of_isFirm`: Laan–Márki–Reimaa
  (2018, Theorem 5.9): in any unitary surjective Morita context $(S, T, P, Q, \theta, \phi)$,
  firmness of $S$ forces $\theta$ to be bijective (and symmetrically for $T$ and $\phi$), so
  strongly Morita equivalent firm semigroups admit a bijective unitary Morita context.
- `PaperLib.Semigroup.FourEltSemigroup.stronglyMoritaEquiv_actTensorSelf`,
  `PaperLib.Semigroup.FourEltSemigroup.moritaPairingSelf_bijective_phi_and_not_injective_theta`,
  `PaperLib.Semigroup.exists_bijective_moritaContext_zmod2`: concrete `[Nontrivial]` witnesses.

## References

- S. Talwar, *Strong Morita equivalence and a generalisation of the Rees theorem*,
  J. Algebra **181** (1996), 371–394, `doi:10.1006/jabr.1996.0125`.
- V. Laan and L. Márki, *Strong Morita equivalence of semigroups with local units*,
  J. Pure Appl. Algebra **215** (2011), 2538–2546, `doi:10.1016/j.jpaa.2011.02.017`.
- M. Kilp, U. Knauer, and A. V. Mikhalev, *Monoids, Acts and Categories*, de Gruyter Expositions
  in Mathematics **29**, Walter de Gruyter, 2000, `doi:10.1515/9783110812909`.

## Tags

semigroup act, firm semigroup, tensor base-change, Morita context, Morita semigroup,
strong Morita equivalence
-/

public section

universe u u' v v' w w₁ w₂

open scoped RightActions

namespace PaperLib

open _root_.Semigroup

namespace Semigroup

open scoped ActTensor

/-! ### 1. Action Pullbacks Along Semigroup Homomorphisms -/

section PullbackActs

/-- Pullback of a left $S$-act $B$ along a semigroup homomorphism $f : R \to_{\mathrm{n}*} S$,
equipped with the left $R$-action $r \bullet b := f(r) \bullet b$. Wrapping $B$ in a dedicated
structure avoids orphan or diamond `SMul` instances. -/
@[ext]
structure LeftActPullback {R S : Type*} [Semigroup R] [Semigroup S] (_f : R →ₙ* S)
    (B : Type*) where
  /-- The underlying element of $B$. -/
  val : B

/-- Pullback of a right $S$-act $A$ along a semigroup homomorphism $f : R \to_{\mathrm{n}*} S$,
equipped with the right $R$-action $a \mathrel{<\!\!\bullet} r := a \mathrel{<\!\!\bullet} f(r)$.
Wrapping $A$ in a dedicated structure avoids orphan or diamond `SMul` instances. -/
@[ext]
structure RightActPullback {R S : Type*} [Semigroup R] [Semigroup S] (_f : R →ₙ* S)
    (A : Type*) where
  /-- The underlying element of $A$. -/
  val : A

namespace LeftActPullback

variable {R S T B : Type*} [Semigroup R] [Semigroup S] (f : R →ₙ* S)

/-- Canonical bijection between `LeftActPullback f B` and $B$. -/
@[expose] def equiv : LeftActPullback f B ≃ B where
  toFun := LeftActPullback.val
  invFun := LeftActPullback.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply (x : LeftActPullback f B) : equiv f x = x.val := by rfl

@[simp, grind =] theorem equiv_symm_apply (b : B) : (equiv f).symm b = ⟨b⟩ := by rfl

/-- Pulled-back left $R$-scalar multiplication $r \bullet \langle b \rangle = \langle f(r) \bullet
b \rangle$. -/
instance instSMul [SMul S B] : SMul R (LeftActPullback f B) where
  smul r x := ⟨f r • x.val⟩

@[simp, grind =] theorem val_smul [SMul S B] (r : R) (x : LeftActPullback f B) :
    (r • x).val = f r • x.val := by rfl

/-- Pulled-back left semigroup action of $R$ on `LeftActPullback f B`. -/
instance instSemigroupAction [SemigroupAction S B] :
    SemigroupAction R (LeftActPullback f B) where
  mul_smul r₁ r₂ x := LeftActPullback.ext (by simp [map_mul, mul_smul])

/-- Pass-through right $T$-scalar multiplication on `LeftActPullback f B`. -/
instance instSMulRight [SMul Tᵐᵒᵖ B] : SMul Tᵐᵒᵖ (LeftActPullback f B) where
  smul t x := ⟨t • x.val⟩

@[simp, grind =] theorem val_op_smul [SMul Tᵐᵒᵖ B] (x : LeftActPullback f B) (t : T) :
    (x <• t).val = x.val <• t := by rfl

/-- Pass-through right semigroup action of $T$ on `LeftActPullback f B`. -/
instance instSemigroupActionRight [Semigroup T] [SemigroupAction Tᵐᵒᵖ B] :
    SemigroupAction Tᵐᵒᵖ (LeftActPullback f B) where
  mul_smul t₁ t₂ x := LeftActPullback.ext (mul_smul t₁ t₂ x.val)

/-- Commutation of the pulled-back left $R$-action with a commuting right $T$-action. -/
instance instSMulCommClass [SMul S B] [SMul Tᵐᵒᵖ B] [SMulCommClass S Tᵐᵒᵖ B] :
    SMulCommClass R Tᵐᵒᵖ (LeftActPullback f B) where
  smul_comm r t x := LeftActPullback.ext (smul_comm (f r) t x.val)

/-- Pulling back a left unitary $S$-act along a surjective homomorphism $f : R \to_{\mathrm{n}*} S$
yields a left unitary $R$-act. -/
theorem isLeftUnitary_of_surjective [SMul S B] {f : R →ₙ* S} (hf : Function.Surjective f)
    (hB : IsLeftUnitary S B) : IsLeftUnitary R (LeftActPullback f B) := by
  rw [isLeftUnitary_iff] at hB ⊢
  intro ⟨b⟩
  obtain ⟨s, b', hb'⟩ := hB b
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨r, ⟨b'⟩, LeftActPullback.ext hb'⟩

/-- Conversely, left unitarity of `LeftActPullback f B` implies left unitarity of $B$. -/
theorem isLeftUnitary_of_pullback [SMul S B] {f : R →ₙ* S}
    (h : IsLeftUnitary R (LeftActPullback f B)) : IsLeftUnitary S B := by
  rw [isLeftUnitary_iff] at h ⊢
  intro b
  obtain ⟨r, ⟨b'⟩, hb'⟩ := h ⟨b⟩
  exact ⟨f r, b', congrArg LeftActPullback.val hb'⟩

/-- For a surjective homomorphism $f : R \to_{\mathrm{n}*} S$, left unitarity is preserved and
reflected by pullback. -/
theorem isLeftUnitary_iff_of_surjective [SMul S B] {f : R →ₙ* S} (hf : Function.Surjective f) :
    IsLeftUnitary R (LeftActPullback f B) ↔ IsLeftUnitary S B :=
  ⟨isLeftUnitary_of_pullback, isLeftUnitary_of_surjective hf⟩

/-- Right $T$-unitarity is preserved and reflected by left pullback. -/
theorem isRightUnitary_iff [Semigroup T] [SMul Tᵐᵒᵖ B] :
    IsRightUnitary T (LeftActPullback f B) ↔ IsRightUnitary T B :=
  Equiv.isRightUnitary_iff (equiv f) fun _ _ ↦ rfl

end LeftActPullback

namespace RightActPullback

variable {R S T A : Type*} [Semigroup R] [Semigroup S] (f : R →ₙ* S)

/-- Canonical bijection between `RightActPullback f A` and $A$. -/
@[expose] def equiv : RightActPullback f A ≃ A where
  toFun := RightActPullback.val
  invFun := RightActPullback.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =] theorem equiv_apply (x : RightActPullback f A) : equiv f x = x.val := by rfl

@[simp, grind =] theorem equiv_symm_apply (a : A) : (equiv f).symm a = ⟨a⟩ := by rfl

/-- Pulled-back right $R$-scalar multiplication $\langle a \rangle \mathrel{<\!\!\bullet} r =
\langle a \mathrel{<\!\!\bullet} f(r) \rangle$. -/
instance instSMul [SMul Sᵐᵒᵖ A] : SMul Rᵐᵒᵖ (RightActPullback f A) where
  smul r x := ⟨MulOpposite.op (f r.unop) • x.val⟩

@[simp, grind =] theorem val_op_smul [SMul Sᵐᵒᵖ A] (x : RightActPullback f A) (r : R) :
    (x <• r).val = x.val <• f r := by rfl

/-- Pulled-back right semigroup action of $R$ on `RightActPullback f A`. -/
instance instSemigroupAction [SemigroupAction Sᵐᵒᵖ A] :
    SemigroupAction Rᵐᵒᵖ (RightActPullback f A) where
  mul_smul r₁ r₂ x := RightActPullback.ext (by
    change MulOpposite.op (f (r₂.unop * r₁.unop)) • x.val =
      MulOpposite.op (f r₁.unop) • (MulOpposite.op (f r₂.unop) • x.val)
    rw [map_mul, MulOpposite.op_mul, mul_smul])

/-- Pass-through left $T$-scalar multiplication on `RightActPullback f A`. -/
instance instSMulLeft [SMul T A] : SMul T (RightActPullback f A) where
  smul t x := ⟨t • x.val⟩

@[simp, grind =] theorem val_smul [SMul T A] (t : T) (x : RightActPullback f A) :
    (t • x).val = t • x.val := by rfl

/-- Pass-through left semigroup action of $T$ on `RightActPullback f A`. -/
instance instSemigroupActionLeft [Semigroup T] [SemigroupAction T A] :
    SemigroupAction T (RightActPullback f A) where
  mul_smul t₁ t₂ x := RightActPullback.ext (mul_smul t₁ t₂ x.val)

/-- Commutation of a commuting left $T$-action with the pulled-back right $R$-action. -/
instance instSMulCommClass [SMul T A] [SMul Sᵐᵒᵖ A] [SMulCommClass T Sᵐᵒᵖ A] :
    SMulCommClass T Rᵐᵒᵖ (RightActPullback f A) where
  smul_comm t r x := RightActPullback.ext (smul_comm t (MulOpposite.op (f r.unop)) x.val)

/-- Pulling back a right unitary $S$-act along a surjective homomorphism $f : R \to_{\mathrm{n}*} S$
yields a right unitary $R$-act. -/
theorem isRightUnitary_of_surjective [SMul Sᵐᵒᵖ A] {f : R →ₙ* S} (hf : Function.Surjective f)
    (hA : IsRightUnitary S A) : IsRightUnitary R (RightActPullback f A) := by
  rw [isRightUnitary_iff] at hA ⊢
  intro ⟨a⟩
  obtain ⟨a', s, ha'⟩ := hA a
  obtain ⟨r, rfl⟩ := hf s
  exact ⟨⟨a'⟩, r, RightActPullback.ext ha'⟩

/-- Conversely, right unitarity of `RightActPullback f A` implies right unitarity of $A$. -/
theorem isRightUnitary_of_pullback [SMul Sᵐᵒᵖ A] {f : R →ₙ* S}
    (h : IsRightUnitary R (RightActPullback f A)) : IsRightUnitary S A := by
  rw [isRightUnitary_iff] at h ⊢
  intro a
  obtain ⟨⟨a'⟩, r, ha'⟩ := h ⟨a⟩
  exact ⟨a', f r, congrArg RightActPullback.val ha'⟩

/-- For a surjective homomorphism $f : R \to_{\mathrm{n}*} S$, right unitarity is preserved and
reflected by pullback. -/
theorem isRightUnitary_iff_of_surjective [SMul Sᵐᵒᵖ A] {f : R →ₙ* S}
    (hf : Function.Surjective f) :
    IsRightUnitary R (RightActPullback f A) ↔ IsRightUnitary S A :=
  ⟨isRightUnitary_of_pullback, isRightUnitary_of_surjective hf⟩

/-- Left $T$-unitarity is preserved and reflected by right pullback. -/
theorem isLeftUnitary_iff [Semigroup T] [SMul T A] :
    IsLeftUnitary T (RightActPullback f A) ↔ IsLeftUnitary T A :=
  Equiv.isLeftUnitary_iff (equiv f) fun _ _ ↦ rfl

end RightActPullback

end PullbackActs

/-! ### 2. Tensor Product Base-Change and Morita Semigroup Base-Change -/

section BaseChange

namespace ActTensor

variable {R S A B : Type*} [Semigroup R] [Semigroup S]
  [SemigroupAction Sᵐᵒᵖ A] [SemigroupAction S B]

/-- Tensor base-change bijection $A \otimes_R B \simeq A \otimes_S B$ along a surjective semigroup
homomorphism $f : R \to_{\mathrm{n}*} S$, where $A$ and $B$ carry the pulled-back $R$-actions. -/
@[expose] def equivOfMulHom {f : R →ₙ* S} (hf : Function.Surjective f) :
    ActTensor R (RightActPullback f A) (LeftActPullback f B) ≃ ActTensor S A B where
  toFun := ActTensor.lift (fun a b ↦ a.val ⊗ₛ b.val) fun a r b ↦
    ActTensor.tmul_smul a.val (f r) b.val
  invFun := ActTensor.lift (fun a b ↦ (⟨a⟩ : RightActPullback f A) ⊗ₛ (⟨b⟩ : LeftActPullback f B))
    fun a s b ↦ by
      obtain ⟨r, rfl⟩ := hf s
      exact ActTensor.tmul_smul (⟨a⟩ : RightActPullback f A) r (⟨b⟩ : LeftActPullback f B)
  left_inv x := ActTensor.inductionOn x fun ⟨_⟩ ⟨_⟩ ↦ rfl
  right_inv y := ActTensor.inductionOn y fun _ _ ↦ rfl

@[simp, grind =] theorem equivOfMulHom_tmul {f : R →ₙ* S} (hf : Function.Surjective f)
    (a : RightActPullback f A) (b : LeftActPullback f B) :
    equivOfMulHom hf (a ⊗ₛ b) = a.val ⊗ₛ b.val := by rfl

@[simp, grind =] theorem equivOfMulHom_symm_tmul {f : R →ₙ* S} (hf : Function.Surjective f)
    (a : A) (b : B) :
    (equivOfMulHom hf).symm (a ⊗ₛ b) =
      (⟨a⟩ : RightActPullback f A) ⊗ₛ (⟨b⟩ : LeftActPullback f B) := by rfl

/-- Left equivariance of `equivOfMulHom` for any commuting left action on $A$. -/
theorem equivOfMulHom_smul {L : Type*} [SMul L A] [SMulCommClass L Sᵐᵒᵖ A]
    {f : R →ₙ* S} (hf : Function.Surjective f) (l : L)
    (x : ActTensor R (RightActPullback f A) (LeftActPullback f B)) :
    equivOfMulHom hf (l • x) = l • equivOfMulHom hf x :=
  ActTensor.inductionOn x fun _ _ ↦ rfl

/-- Right equivariance of `equivOfMulHom` for any commuting right action on $B$. -/
theorem equivOfMulHom_op_smul {U : Type*} [SMul Uᵐᵒᵖ B] [SMulCommClass S Uᵐᵒᵖ B]
    {f : R →ₙ* S} (hf : Function.Surjective f)
    (x : ActTensor R (RightActPullback f A) (LeftActPullback f B)) (u : U) :
    equivOfMulHom hf (x <• u) = equivOfMulHom hf x <• u :=
  ActTensor.inductionOn x fun _ _ ↦ rfl

/-- **Laan–Reimaa tensor base-change**: for a factorizable semigroup $S$, tensoring over
$S \otimes_S S$ (via $\mu_S : S \otimes_S S \to_{\mathrm{n}*} S$) is canonically equivalent to
tensoring over $S$: $A \otimes_{S \otimes_S S} B \simeq A \otimes_S B$. -/
@[expose] def equivActTensorSelf (hS : IsFactorizable S) :
    ActTensor (ActTensor S S S) (RightActPullback (mulMapHom S) A)
      (LeftActPullback (mulMapHom S) B) ≃ ActTensor S A B :=
  equivOfMulHom (f := mulMapHom S) fun s ↦ by
    obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
    exact ⟨s₁ ⊗ₛ s₂, rfl⟩

@[simp, grind =] theorem equivActTensorSelf_tmul (hS : IsFactorizable S)
    (a : RightActPullback (mulMapHom S) A) (b : LeftActPullback (mulMapHom S) B) :
    equivActTensorSelf hS (a ⊗ₛ b) = a.val ⊗ₛ b.val := by rfl

@[simp, grind =] theorem equivActTensorSelf_symm_tmul (hS : IsFactorizable S) (a : A) (b : B) :
    (equivActTensorSelf hS).symm (a ⊗ₛ b) =
      (⟨a⟩ : RightActPullback (mulMapHom S) A) ⊗ₛ (⟨b⟩ : LeftActPullback (mulMapHom S) B) := by rfl

/-- Left equivariance of `equivActTensorSelf`. -/
theorem equivActTensorSelf_smul {L : Type*} [SMul L A] [SMulCommClass L Sᵐᵒᵖ A]
    (hS : IsFactorizable S) (l : L)
    (x : ActTensor (ActTensor S S S) (RightActPullback (mulMapHom S) A)
      (LeftActPullback (mulMapHom S) B)) :
    equivActTensorSelf hS (l • x) = l • equivActTensorSelf hS x :=
  equivOfMulHom_smul _ l x

/-- Right equivariance of `equivActTensorSelf`. -/
theorem equivActTensorSelf_op_smul {U : Type*} [SMul Uᵐᵒᵖ B] [SMulCommClass S Uᵐᵒᵖ B]
    (hS : IsFactorizable S)
    (x : ActTensor (ActTensor S S S) (RightActPullback (mulMapHom S) A)
      (LeftActPullback (mulMapHom S) B)) (u : U) :
    equivActTensorSelf hS (x <• u) = equivActTensorSelf hS x <• u :=
  equivOfMulHom_op_smul _ x u

end ActTensor

namespace BiactPairing

variable {R S P Q : Type*} [Semigroup R] [Semigroup S]
  [SemigroupAction S P] [SemigroupAction Sᵐᵒᵖ Q]

/-- Push forward a biact pairing $\beta : P \times Q \to R$ on pulled-back $R$-acts along a
semigroup homomorphism $f : R \to_{\mathrm{n}*} S$ to obtain an $S$-valued biact pairing
$f \circ \beta : P \times Q \to S$, provided $f$ is surjective. -/
@[expose] def compMulHom {f : R →ₙ* S} (hf : Function.Surjective f)
    (β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q)) : BiactPairing S P Q where
  toFun p q := f (β ⟨p⟩ ⟨q⟩)
  map_smul_left s p q := by
    obtain ⟨r, rfl⟩ := hf s
    have h := β.map_smul_left r ⟨p⟩ ⟨q⟩
    change f (β (r • ⟨p⟩) ⟨q⟩) = f r * f (β ⟨p⟩ ⟨q⟩)
    rw [h, map_mul]
  map_smul_right p q s := by
    obtain ⟨r, rfl⟩ := hf s
    have h := β.map_smul_right ⟨p⟩ ⟨q⟩ r
    change f (β ⟨p⟩ (⟨q⟩ <• r)) = f (β ⟨p⟩ ⟨q⟩) * f r
    rw [h, map_mul]

@[simp, grind =] theorem compMulHom_apply {f : R →ₙ* S} (hf : Function.Surjective f)
    (β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q)) (p : P) (q : Q) :
    compMulHom hf β p q = f (β ⟨p⟩ ⟨q⟩) := by rfl

/-- If both $f : R \to_{\mathrm{n}*} S$ and $\beta$ are surjective, then `compMulHom hf β` is
surjective. -/
theorem isSurjective_compMulHom {f : R →ₙ* S} (hf : Function.Surjective f)
    {β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q)} (hβ : β.IsSurjective) :
    (compMulHom hf β).IsSurjective := by
  rw [isSurjective_iff] at hβ ⊢
  intro s
  obtain ⟨r, rfl⟩ := hf s
  obtain ⟨⟨p⟩, ⟨q⟩, hpq⟩ := hβ r
  exact ⟨p, q, congrArg f hpq⟩

end BiactPairing

namespace MoritaSemigroup

variable {R S P Q : Type*} [Semigroup R] [Semigroup S]
  [SemigroupAction S P] [SemigroupAction Sᵐᵒᵖ Q]

/-- Base-change semigroup isomorphism
$\mathcal{M}(R; P, Q; \beta) \simeq^* \mathcal{M}(S; P, Q; f \circ \beta)$ along a surjective
homomorphism $f : R \to_{\mathrm{n}*} S$, where $P$ and $Q$ carry the pulled-back $R$-actions. -/
@[expose] def mulEquivCompMulHom {f : R →ₙ* S} (hf : Function.Surjective f)
    (β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q)) :
    MoritaSemigroup β ≃* MoritaSemigroup (BiactPairing.compMulHom hf β) where
  toFun x := ⟨ActTensor.equivOfMulHom hf x.toTensor⟩
  invFun y := ⟨(ActTensor.equivOfMulHom hf).symm y.toTensor⟩
  left_inv x := MoritaSemigroup.ext ((ActTensor.equivOfMulHom hf).left_inv x.toTensor)
  right_inv y := MoritaSemigroup.ext ((ActTensor.equivOfMulHom hf).right_inv y.toTensor)
  map_mul' x y := by
    refine MoritaSemigroup.inductionOn x fun q₁ p₁ ↦ MoritaSemigroup.inductionOn y fun q₂ p₂ ↦ ?_
    change (⟨ActTensor.equivOfMulHom hf (tmul q₁ p₁ * tmul q₂ p₂).toTensor⟩ :
        MoritaSemigroup (BiactPairing.compMulHom hf β)) =
      ⟨ActTensor.equivOfMulHom hf (tmul q₁ p₁).toTensor⟩ *
        ⟨ActTensor.equivOfMulHom hf (tmul q₂ p₂).toTensor⟩
    rw [tmul_mul_tmul, toTensor_tmul, toTensor_tmul, toTensor_tmul, ActTensor.equivOfMulHom_tmul,
      ActTensor.equivOfMulHom_tmul, ActTensor.equivOfMulHom_tmul, LeftActPullback.val_smul,
      ← tmul_def, ← tmul_def, ← tmul_def, tmul_mul_tmul, BiactPairing.compMulHom_apply]

@[simp, grind =] theorem mulEquivCompMulHom_tmul {f : R →ₙ* S} (hf : Function.Surjective f)
    (β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q))
    (q : RightActPullback f Q) (p : LeftActPullback f P) :
    mulEquivCompMulHom hf β (tmul q p) = tmul q.val p.val := by
  apply MoritaSemigroup.ext
  change ActTensor.equivOfMulHom hf (tmul q p).toTensor = (tmul q.val p.val).toTensor
  rw [toTensor_tmul, toTensor_tmul, ActTensor.equivOfMulHom_tmul]

@[simp, grind =] theorem mulEquivCompMulHom_symm_tmul {f : R →ₙ* S} (hf : Function.Surjective f)
    (β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q)) (q : Q) (p : P) :
    (mulEquivCompMulHom hf β).symm (tmul q p) = tmul ⟨q⟩ ⟨p⟩ := by
  apply MoritaSemigroup.ext
  change (ActTensor.equivOfMulHom hf).symm (tmul q p).toTensor = (tmul ⟨q⟩ ⟨p⟩).toTensor
  rw [toTensor_tmul, toTensor_tmul, ActTensor.equivOfMulHom_symm_tmul]

/-- Unitarity is preserved and reflected across `mulEquivCompMulHom`. -/
theorem isUnitary_compMulHom_iff {f : R →ₙ* S} (hf : Function.Surjective f)
    (β : BiactPairing R (LeftActPullback f P) (RightActPullback f Q)) :
    IsUnitary (BiactPairing.compMulHom hf β) ↔ IsUnitary β := by
  rw [isUnitary_iff, isUnitary_iff, LeftActPullback.isLeftUnitary_iff_of_surjective hf,
    RightActPullback.isRightUnitary_iff_of_surjective hf]

/-- Specialization of `mulEquivCompMulHom` to $\mu_S : S \otimes_S S \to_{\mathrm{n}*} S$ for a
factorizable semigroup $S$: every Morita semigroup over $S \otimes_S S$ on pulled-back $S$-acts is
isomorphic to the pushed-forward Morita semigroup over $S$. -/
@[expose] def mulEquivBaseChangeSelf (hS : IsFactorizable S)
    (β : BiactPairing (ActTensor S S S) (LeftActPullback (ActTensor.mulMapHom S) P)
      (RightActPullback (ActTensor.mulMapHom S) Q)) :
    MoritaSemigroup β ≃*
      MoritaSemigroup (BiactPairing.compMulHom (f := ActTensor.mulMapHom S)
        (fun s ↦ let ⟨s₁, s₂, h⟩ := isFactorizable_iff.mp hS s; ⟨s₁ ⊗ₛ s₂, h.symm⟩) β) :=
  mulEquivCompMulHom _ β

@[simp, grind =] theorem mulEquivBaseChangeSelf_tmul (hS : IsFactorizable S)
    (β : BiactPairing (ActTensor S S S) (LeftActPullback (ActTensor.mulMapHom S) P)
      (RightActPullback (ActTensor.mulMapHom S) Q))
    (q : RightActPullback (ActTensor.mulMapHom S) Q)
    (p : LeftActPullback (ActTensor.mulMapHom S) P) :
    mulEquivBaseChangeSelf hS β (tmul q p) = tmul q.val p.val :=
  mulEquivCompMulHom_tmul _ β q p

end MoritaSemigroup

end BaseChange

/-! ### 3. Laan–Reimaa Theorem 2.6 and Proposition 4.7 -/

section LaanReimaa

variable {S : Type u} [Semigroup S]

private lemma leftActSelf_reassoc (a b a₁ a₂ b₁ b₂ : S) (ha : a = a₁ * a₂) (hb : b = b₁ * b₂) :
    (a ⊗ₛ (b₁ ⊗ₛ b₂ : ActTensor S S S) : ActTensor S S (ActTensor S S S)) =
      a₁ ⊗ₛ (a₂ ⊗ₛ b) := by
  calc (a ⊗ₛ (b₁ ⊗ₛ b₂ : ActTensor S S S) : ActTensor S S (ActTensor S S S))
      = (a₁ <• a₂) ⊗ₛ (b₁ ⊗ₛ b₂) := by rw [ha]; rfl
    _ = a₁ ⊗ₛ (a₂ • (b₁ ⊗ₛ b₂)) := ActTensor.tmul_smul a₁ a₂ (b₁ ⊗ₛ b₂)
    _ = a₁ ⊗ₛ ((a₂ <• b₁) ⊗ₛ b₂) := rfl
    _ = a₁ ⊗ₛ (a₂ ⊗ₛ (b₁ * b₂)) := by
        congr 1
        exact ActTensor.tmul_smul a₂ b₁ b₂
    _ = a₁ ⊗ₛ (a₂ ⊗ₛ b) := by rw [← hb]

/-- **Laan–Reimaa Theorem 2.6 (left act firmness)**: if $S$ is factorizable, then $S \otimes_S S$
is firm as a left $S$-act. -/
theorem IsFactorizable.isLeftFirm_actTensorSelf (hS : IsFactorizable S) :
    IsLeftFirm S (ActTensor S S S) := by
  classical
  have hfac : ∀ s : S, ∃ s₁ s₂ : S, s = s₁ * s₂ := isFactorizable_iff.mp hS
  let u₁ (s : S) : S := (hfac s).choose
  let u₂ (s : S) : S := (hfac s).choose_spec.choose
  have hu (s : S) : s = u₁ s * u₂ s := (hfac s).choose_spec.choose_spec
  let Φ : S → S → ActTensor S S (ActTensor S S S) := fun a b ↦ a ⊗ₛ (u₁ b ⊗ₛ u₂ b)
  have hΦ_eq : ∀ (a b w₁ w₂ : S), b = w₁ * w₂ → Φ a b = a ⊗ₛ (w₁ ⊗ₛ w₂) := by
    intro a b w₁ w₂ hb
    obtain ⟨a₁, a₂, ha⟩ := hfac a
    exact (leftActSelf_reassoc a b a₁ a₂ (u₁ b) (u₂ b) ha (hu b)).trans
      (leftActSelf_reassoc a b a₁ a₂ w₁ w₂ ha hb).symm
  have hΦ_bal : ∀ (a s b : S), Φ (a <• s) b = Φ a (s • b) := by
    intro a s b
    have hsb : s * b = (s * u₁ b) * u₂ b := by rw [mul_assoc, ← hu b]
    calc Φ (a <• s) b = (a <• s) ⊗ₛ (u₁ b ⊗ₛ u₂ b) := rfl
      _ = a ⊗ₛ (s • (u₁ b ⊗ₛ u₂ b)) := ActTensor.tmul_smul a s (u₁ b ⊗ₛ u₂ b)
      _ = a ⊗ₛ ((s * u₁ b) ⊗ₛ u₂ b) := rfl
      _ = Φ a (s * b) := (hΦ_eq a (s * b) (s * u₁ b) (u₂ b) hsb).symm
  let σ : ActTensor S S S → ActTensor S S (ActTensor S S S) := ActTensor.lift Φ hΦ_bal
  rw [isLeftFirm_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨σ, fun z ↦ ?_, fun x ↦ ?_⟩
  · refine ActTensor.inductionOn z fun s y ↦ ActTensor.inductionOn y fun a b ↦ ?_
    change Φ (s * a) b = s ⊗ₛ (a ⊗ₛ b)
    have h1 : Φ (s * a) b = (s * a) ⊗ₛ (u₁ b ⊗ₛ u₂ b) := rfl
    rw [h1]
    exact leftActSelf_reassoc (s * a) b s a (u₁ b) (u₂ b) rfl (hu b)
  · refine ActTensor.inductionOn x fun a b ↦ ?_
    change (a * u₁ b) ⊗ₛ u₂ b = a ⊗ₛ b
    exact (ActTensor.tmul_smul a (u₁ b) (u₂ b)).trans
      (by change a ⊗ₛ (u₁ b * u₂ b) = _; rw [← hu b])

private lemma rightActSelf_reassoc (a b a₁ a₂ b₁ b₂ : S) (ha : a = a₁ * a₂) (hb : b = b₁ * b₂) :
    (((a₁ ⊗ₛ a₂ : ActTensor S S S) ⊗ₛ b) : ActTensor S (ActTensor S S S) S) =
      (a ⊗ₛ b₁) ⊗ₛ b₂ := by
  calc (((a₁ ⊗ₛ a₂ : ActTensor S S S) ⊗ₛ b) : ActTensor S (ActTensor S S S) S)
      = (a₁ ⊗ₛ a₂) ⊗ₛ (b₁ • b₂) := by rw [hb]; rfl
    _ = ((a₁ ⊗ₛ a₂) <• b₁) ⊗ₛ b₂ := (ActTensor.tmul_smul (a₁ ⊗ₛ a₂) b₁ b₂).symm
    _ = (a₁ ⊗ₛ (a₂ • b₁)) ⊗ₛ b₂ := rfl
    _ = ((a₁ * a₂) ⊗ₛ b₁) ⊗ₛ b₂ := by
        congr 1
        exact (ActTensor.tmul_smul a₁ a₂ b₁).symm
    _ = (a ⊗ₛ b₁) ⊗ₛ b₂ := by rw [← ha]

/-- **Laan–Reimaa Theorem 2.6 (right act firmness)**: if $S$ is factorizable, then $S \otimes_S S$
is firm as a right $S$-act. -/
theorem IsFactorizable.isRightFirm_actTensorSelf (hS : IsFactorizable S) :
    IsRightFirm S (ActTensor S S S) := by
  classical
  have hfac : ∀ s : S, ∃ s₁ s₂ : S, s = s₁ * s₂ := isFactorizable_iff.mp hS
  let u₁ (s : S) : S := (hfac s).choose
  let u₂ (s : S) : S := (hfac s).choose_spec.choose
  have hu (s : S) : s = u₁ s * u₂ s := (hfac s).choose_spec.choose_spec
  let Φ : S → S → ActTensor S (ActTensor S S S) S := fun a b ↦ (u₁ a ⊗ₛ u₂ a) ⊗ₛ b
  have hΦ_eq : ∀ (a b w₁ w₂ : S), a = w₁ * w₂ → Φ a b = (w₁ ⊗ₛ w₂) ⊗ₛ b := by
    intro a b w₁ w₂ ha
    obtain ⟨b₁, b₂, hb⟩ := hfac b
    exact (rightActSelf_reassoc a b (u₁ a) (u₂ a) b₁ b₂ (hu a) hb).trans
      (rightActSelf_reassoc a b w₁ w₂ b₁ b₂ ha hb).symm
  have hΦ_bal : ∀ (a s b : S), Φ (a <• s) b = Φ a (s • b) := by
    intro a s b
    have has : a * s = u₁ a * (u₂ a * s) := by rw [← mul_assoc, ← hu a]
    calc Φ (a <• s) b = (u₁ a ⊗ₛ (u₂ a * s)) ⊗ₛ b := hΦ_eq (a * s) b (u₁ a) (u₂ a * s) has
      _ = ((u₁ a ⊗ₛ u₂ a) <• s) ⊗ₛ b := rfl
      _ = (u₁ a ⊗ₛ u₂ a) ⊗ₛ (s • b) := ActTensor.tmul_smul (u₁ a ⊗ₛ u₂ a) s b
      _ = Φ a (s • b) := rfl
  let σ : ActTensor S S S → ActTensor S (ActTensor S S S) S := ActTensor.lift Φ hΦ_bal
  rw [isRightFirm_iff]
  refine Function.bijective_iff_has_inverse.mpr ⟨σ, fun z ↦ ?_, fun x ↦ ?_⟩
  · refine ActTensor.inductionOn z fun y s ↦ ActTensor.inductionOn y fun a b ↦ ?_
    change Φ a (b * s) = (a ⊗ₛ b) ⊗ₛ s
    exact rightActSelf_reassoc a (b * s) (u₁ a) (u₂ a) b s (hu a) rfl
  · refine ActTensor.inductionOn x fun a b ↦ ?_
    change u₁ a ⊗ₛ (u₂ a * b) = a ⊗ₛ b
    exact (ActTensor.tmul_smul (u₁ a) (u₂ a) b).symm.trans
      (by change (u₁ a * u₂ a) ⊗ₛ b = _; rw [← hu a])

end LaanReimaa

section MoritaPairingSelf

namespace ActTensor

/-- **Laan–Reimaa Proposition 4.7**: the canonical Morita context
$(S, S \otimes_S S, {}_S S_{S \otimes_S S}, {}_{S \otimes_S S} S_S, \theta, \phi)$ connecting any
semigroup $S$ with $S \otimes_S S$, where $P = \mathrm{RightActPullback}\;\mu_S\;S$,
$Q = \mathrm{LeftActPullback}\;\mu_S\;S$, $\theta(p \otimes_{S \otimes_S S} q) = p q$, and
$\phi(q \otimes_S p) = q \otimes_S p$. -/
@[expose] def moritaPairingSelf (S : Type u) [Semigroup S] :
    MoritaPairing S (ActTensor S S S)
      (RightActPullback (mulMapHom S) S) (LeftActPullback (mulMapHom S) S) where
  theta := ActTensor.lift (fun p q ↦ p.val * q.val) fun p t q ↦ mul_assoc p.val (mulMap S t) q.val
  phi := ActTensor.lift (fun q p ↦ (q.val ⊗ₛ p.val : ActTensor S S S)) fun q s p ↦
    ActTensor.tmul_smul q.val s p.val
  theta_smul s x := ActTensor.inductionOn x fun p q ↦ mul_assoc s p.val q.val
  theta_op_smul x s := ActTensor.inductionOn x fun p q ↦ (mul_assoc p.val q.val s).symm
  phi_smul t y := ActTensor.inductionOn y fun q p ↦ by
    change (mulMap S t * q.val) ⊗ₛ p.val = t * (q.val ⊗ₛ p.val)
    rw [mul_eq_mulMap_smul]; rfl
  phi_op_smul y t := ActTensor.inductionOn y fun q p ↦ by
    change q.val ⊗ₛ (p.val * mulMap S t) = (q.val ⊗ₛ p.val) * t
    rw [mul_eq_op_smul_mulMap]; rfl
  theta_smul_eq_smul_phi p q p' := RightActPullback.ext (mul_assoc p.val q.val p'.val)
  op_smul_theta_eq_phi_smul q' p q := LeftActPullback.ext (mul_assoc q'.val p.val q.val).symm

@[simp, grind =] theorem moritaPairingSelf_theta_tmul {S : Type u} [Semigroup S]
    (p : RightActPullback (mulMapHom S) S) (q : LeftActPullback (mulMapHom S) S) :
    (moritaPairingSelf S).theta (p ⊗ₛ q) = p.val * q.val := by rfl

@[simp, grind =] theorem moritaPairingSelf_phi_tmul {S : Type u} [Semigroup S]
    (q : LeftActPullback (mulMapHom S) S) (p : RightActPullback (mulMapHom S) S) :
    (moritaPairingSelf S).phi (q ⊗ₛ p) = q.val ⊗ₛ p.val := by rfl

/-- The map $\phi$ of `moritaPairingSelf S` is unconditionally bijective for every semigroup $S$. -/
theorem moritaPairingSelf_bijective_phi (S : Type u) [Semigroup S] :
    Function.Bijective (moritaPairingSelf S).phi := by
  let inv : ActTensor S S S →
      ActTensor S (LeftActPullback (mulMapHom S) S) (RightActPullback (mulMapHom S) S) :=
    ActTensor.lift (fun a b ↦ (⟨a⟩ : LeftActPullback (mulMapHom S) S) ⊗ₛ
      (⟨b⟩ : RightActPullback (mulMapHom S) S)) fun a s b ↦
      ActTensor.tmul_smul (⟨a⟩ : LeftActPullback (mulMapHom S) S) s
        (⟨b⟩ : RightActPullback (mulMapHom S) S)
  refine Function.bijective_iff_has_inverse.mpr ⟨inv, fun x ↦ ?_, fun y ↦ ?_⟩
  · exact ActTensor.inductionOn x fun ⟨_⟩ ⟨_⟩ ↦ rfl
  · exact ActTensor.inductionOn y fun _ _ ↦ rfl

variable {S : Type u} [Semigroup S]

/-- If $S$ is factorizable, then `moritaPairingSelf S` is unitary. -/
theorem moritaPairingSelf_isUnitary (hS : IsFactorizable S) :
    (moritaPairingSelf S).IsUnitary := by
  have hmul : Function.Surjective (mulMapHom S) := fun s ↦ by
    obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
    exact ⟨s₁ ⊗ₛ s₂, rfl⟩
  rw [MoritaPairing.isUnitary_iff, isBiunitary_iff, isBiunitary_iff]
  exact ⟨⟨(RightActPullback.isLeftUnitary_iff (mulMapHom S)).mpr hS.isLeftUnitary_self,
      RightActPullback.isRightUnitary_of_surjective hmul hS.isRightUnitary_self⟩,
    ⟨LeftActPullback.isLeftUnitary_of_surjective hmul hS.isLeftUnitary_self,
      (LeftActPullback.isRightUnitary_iff (mulMapHom S)).mpr hS.isRightUnitary_self⟩⟩

/-- If $S$ is factorizable, then `moritaPairingSelf S` is surjective. -/
theorem moritaPairingSelf_isSurjective (hS : IsFactorizable S) :
    (moritaPairingSelf S).IsSurjective := by
  rw [MoritaPairing.isSurjective_iff]
  refine ⟨fun s ↦ ?_, (moritaPairingSelf_bijective_phi S).2⟩
  obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
  exact ⟨⟨s₁⟩ ⊗ₛ ⟨s₂⟩, rfl⟩

/-- For a factorizable semigroup $S$, the left Morita semigroup of `moritaPairingSelf S` is
canonically isomorphic to $S \otimes_S S$. -/
@[expose] def moritaPairingSelfLeftMulEquiv (hS : IsFactorizable S) :
    MoritaSemigroup (moritaPairingSelf S).leftPairing ≃* ActTensor S S S where
  toFun x := equivActTensorSelf hS x.toTensor
  invFun y := ⟨(equivActTensorSelf hS).symm y⟩
  left_inv x := MoritaSemigroup.ext ((equivActTensorSelf hS).left_inv x.toTensor)
  right_inv y := (equivActTensorSelf hS).right_inv y
  map_mul' x y := by
    refine MoritaSemigroup.inductionOn x fun p₁ q₁ ↦ MoritaSemigroup.inductionOn y fun p₂ q₂ ↦ ?_
    rw [MoritaSemigroup.tmul_mul_tmul, MoritaSemigroup.toTensor_tmul,
      MoritaSemigroup.toTensor_tmul, MoritaSemigroup.toTensor_tmul,
      equivActTensorSelf_tmul, equivActTensorSelf_tmul, equivActTensorSelf_tmul,
      MoritaPairing.leftPairing_apply, moritaPairingSelf_phi_tmul]
    change (p₁.val ⊗ₛ ((q₁.val * p₂.val) * q₂.val) : ActTensor S S S) =
      (p₁.val ⊗ₛ q₁.val) * (p₂.val ⊗ₛ q₂.val)
    exact (tmul_mul_tmul_right p₁.val q₁.val p₂.val q₂.val).symm

@[simp, grind =] theorem moritaPairingSelfLeftMulEquiv_tmul (hS : IsFactorizable S)
    (p : RightActPullback (mulMapHom S) S) (q : LeftActPullback (mulMapHom S) S) :
    moritaPairingSelfLeftMulEquiv hS (MoritaSemigroup.tmul p q) = p.val ⊗ₛ q.val := by
  change equivActTensorSelf hS
    (MoritaSemigroup.tmul (β := (moritaPairingSelf S).leftPairing) p q).toTensor =
      p.val ⊗ₛ q.val
  rw [MoritaSemigroup.toTensor_tmul, equivActTensorSelf_tmul]

@[simp, grind =] theorem moritaPairingSelfLeftMulEquiv_symm_tmul (hS : IsFactorizable S)
    (s₁ s₂ : S) :
    (moritaPairingSelfLeftMulEquiv hS).symm (s₁ ⊗ₛ s₂) = MoritaSemigroup.tmul ⟨s₁⟩ ⟨s₂⟩ := by
  apply MoritaSemigroup.ext
  change (equivActTensorSelf hS).symm (s₁ ⊗ₛ s₂) =
    (MoritaSemigroup.tmul (β := (moritaPairingSelf S).leftPairing) ⟨s₁⟩ ⟨s₂⟩).toTensor
  rw [MoritaSemigroup.toTensor_tmul, equivActTensorSelf_symm_tmul]

/-- Under `moritaPairingSelfLeftMulEquiv`, the Morita homomorphism
`(moritaPairingSelf S).thetaHom` corresponds to $\mu_S : S \otimes_S S \to_{\mathrm{n}*} S$. -/
theorem moritaPairingSelf_thetaHom_comp (hS : IsFactorizable S) :
    (moritaPairingSelf S).thetaHom.comp (moritaPairingSelfLeftMulEquiv hS).symm.toMulHom =
      mulMapHom S := by
  ext x
  refine ActTensor.inductionOn x fun s₁ s₂ ↦ ?_
  change (moritaPairingSelf S).thetaHom ((moritaPairingSelfLeftMulEquiv hS).symm (s₁ ⊗ₛ s₂)) =
    mulMapHom S (s₁ ⊗ₛ s₂)
  rw [moritaPairingSelfLeftMulEquiv_symm_tmul, MoritaPairing.thetaHom_tmul,
    moritaPairingSelf_theta_tmul, mulMapHom_apply, mulMap_tmul]

end ActTensor

/-- **Laan–Reimaa Proposition 4.7 (strong Morita equivalence)**: every factorizable semigroup $S$
is strongly Morita equivalent to $S \otimes_S S$. -/
theorem IsFactorizable.stronglyMoritaEquiv_actTensorSelf {S : Type u} [Semigroup S]
    (hS : IsFactorizable S) :
    StronglyMoritaEquiv S (ActTensor S S S) :=
  StronglyMoritaEquiv.of_context (ActTensor.moritaPairingSelf S)
    (ActTensor.moritaPairingSelf_isUnitary hS) (ActTensor.moritaPairingSelf_isSurjective hS)

end MoritaPairingSelf

/-! ### 4. Talwar's Theorem (1996, Theorem 5): Morita Semigroups Are Strongly Morita Equivalent -/

section Talwar

namespace MoritaSemigroup

section Actions

variable {S : Type u} {P : Type w₁} {Q : Type w₂} [Semigroup S]
  [SemigroupAction S P] [SemigroupAction Sᵐᵒᵖ Q]

/-- Canonical right action of `MoritaSemigroup β` on $P$:
$p \mathrel{<\!\!\bullet} (q' \otimes p') = \beta(p, q') \bullet p'$. -/
@[instance_reducible]
private def rightActP (β : BiactPairing S P Q) :
    SemigroupAction (MoritaSemigroup β)ᵐᵒᵖ P where
  smul m p := MoritaSemigroup.lift (fun q' p' ↦ β p q' • p')
    (fun q' s p' ↦ by rw [BiactPairing.map_smul_right', mul_smul]) m.unop
  mul_smul m₁ m₂ p := by
    induction m₁ using MulOpposite.rec' with
    | h x₁ =>
      induction m₂ using MulOpposite.rec' with
      | h x₂ =>
        refine MoritaSemigroup.inductionOn x₁ fun q₁ p₁ ↦
          MoritaSemigroup.inductionOn x₂ fun q₂ p₂ ↦ ?_
        change MoritaSemigroup.lift _ _ (tmul q₂ p₂ * tmul q₁ p₁) =
          MoritaSemigroup.lift (fun q' p' ↦ β (MoritaSemigroup.lift _ _ (tmul q₂ p₂)) q' • p')
            _ (tmul q₁ p₁)
        rw [tmul_mul_tmul, lift_tmul, lift_tmul, lift_tmul, BiactPairing.map_smul_left', mul_smul]

private lemma rightActP_op_smul_tmul (β : BiactPairing S P Q) (p : P) (q' : Q) (p' : P) :
    let _instMP : SemigroupAction (MoritaSemigroup β)ᵐᵒᵖ P := rightActP β
    p <• tmul (β := β) q' p' = β p q' • p' := by
  let _instMP : SemigroupAction (MoritaSemigroup β)ᵐᵒᵖ P := rightActP β
  change MoritaSemigroup.lift (β := β) (fun q'' p'' ↦ β p q'' • p'') _
    (MulOpposite.op (tmul (β := β) q' p')).unop = β p q' • p'
  rw [MulOpposite.unop_op, lift_tmul]

/-- Canonical left action of `MoritaSemigroup β` on $Q$:
$(q \otimes p) \bullet q' = q \mathrel{<\!\!\bullet} \beta(p, q')$. -/
@[instance_reducible]
private def leftActQ (β : BiactPairing S P Q) :
    SemigroupAction (MoritaSemigroup β) Q where
  smul m q' := MoritaSemigroup.lift (fun q p ↦ q <• β p q')
    (fun q s p ↦ by
      rw [BiactPairing.map_smul_left', ← mul_smul, ← MulOpposite.op_mul]) m
  mul_smul m₁ m₂ q' := by
    refine MoritaSemigroup.inductionOn m₁ fun q₁ p₁ ↦
      MoritaSemigroup.inductionOn m₂ fun q₂ p₂ ↦ ?_
    change MoritaSemigroup.lift _ _ (tmul q₁ p₁ * tmul q₂ p₂) =
      MoritaSemigroup.lift (fun q p ↦ q <• β p (MoritaSemigroup.lift _ _ (tmul q₂ p₂)))
        _ (tmul q₁ p₁)
    rw [tmul_mul_tmul, lift_tmul, lift_tmul, lift_tmul, BiactPairing.map_smul_left',
      BiactPairing.map_smul_right']

private lemma leftActQ_smul_tmul (β : BiactPairing S P Q) (q : Q) (p : P) (q' : Q) :
    let _instMQ : SemigroupAction (MoritaSemigroup β) Q := leftActQ β
    tmul (β := β) q p • q' = q <• β p q' := by
  let _instMQ : SemigroupAction (MoritaSemigroup β) Q := leftActQ β
  exact lift_tmul _ _ q p

/-- **Talwar (1996, Theorem 5, unitary case)**: every unitary, surjectively defined Morita
semigroup $\mathcal{M}(S; P, Q; \beta)$ is strongly Morita equivalent to $S$. -/
theorem stronglyMoritaEquiv_of_isUnitary {β : BiactPairing S P Q}
    (hu : IsUnitary β) (hs : IsSurjectivelyDefined β) :
    StronglyMoritaEquiv S (MoritaSemigroup β) := by
  rw [isUnitary_iff] at hu
  rw [isSurjectivelyDefined_iff, BiactPairing.isSurjective_iff] at hs
  let M := MoritaSemigroup β
  let _instMP : SemigroupAction Mᵐᵒᵖ P := rightActP β
  have hP_tmul : ∀ (p : P) (q' : Q) (p' : P), p <• tmul q' p' = β p q' • p' :=
    rightActP_op_smul_tmul β
  let _instCommP : SMulCommClass S Mᵐᵒᵖ P :=
    { smul_comm := fun s m p ↦ by
        induction m using MulOpposite.rec' with
        | h x =>
          refine MoritaSemigroup.inductionOn x fun q' p' ↦ ?_
          change s • (p <• tmul q' p') = (s • p) <• tmul q' p'
          rw [hP_tmul, hP_tmul, BiactPairing.map_smul_left', mul_smul] }
  let _instMQ : SemigroupAction M Q := leftActQ β
  have hQ_tmul : ∀ (q : Q) (p : P) (q' : Q), tmul q p • q' = q <• β p q' :=
    leftActQ_smul_tmul β
  let _instCommQ : SMulCommClass M Sᵐᵒᵖ Q :=
    { smul_comm := fun m s q ↦ by
        refine MoritaSemigroup.inductionOn m fun q' p' ↦ ?_
        change tmul q' p' • (q <• s.unop) = (tmul q' p' • q) <• s.unop
        rw [hQ_tmul, hQ_tmul, BiactPairing.map_smul_right']
        rw [MulOpposite.op_mul, mul_smul] }
  let C : MoritaPairing S M P Q :=
    { theta := ActTensor.lift (fun p q ↦ β p q) fun p m q ↦ by
        refine MoritaSemigroup.inductionOn m fun q' p' ↦ ?_
        rw [hP_tmul, hQ_tmul, BiactPairing.map_smul_left', BiactPairing.map_smul_right']
      phi := ActTensor.lift (fun q p ↦ tmul q p) fun q s p ↦ tmul_smul q s p
      theta_smul := fun s x ↦ ActTensor.inductionOn x fun p q ↦ β.map_smul_left s p q
      theta_op_smul := fun x s ↦ ActTensor.inductionOn x fun p q ↦ β.map_smul_right p q s
      phi_smul := fun m y ↦
        MoritaSemigroup.inductionOn m fun q₀ p₀ ↦
          ActTensor.inductionOn y fun q p ↦ by
            simp only [ActTensor.smul_tmul, ActTensor.lift_tmul, hQ_tmul]
            exact (tmul_mul_tmul_left q₀ p₀ q p).symm
      phi_op_smul := fun y m ↦
        MoritaSemigroup.inductionOn m fun q₀ p₀ ↦
          ActTensor.inductionOn y fun q p ↦ by
            simp only [ActTensor.tmul_op_smul, ActTensor.lift_tmul, hP_tmul]
            exact (tmul_mul_tmul q p q₀ p₀).symm
      theta_smul_eq_smul_phi := fun p q p' ↦ (hP_tmul p q p').symm
      op_smul_theta_eq_phi_smul := fun q' p q ↦ (hQ_tmul q' p q).symm }
  have huP : IsBiunitary S M P := by
    refine ⟨hu.1, ?_⟩
    rw [isRightUnitary_iff]
    intro p
    obtain ⟨s, p', hp'⟩ := isLeftUnitary_iff.mp hu.1 p
    obtain ⟨p₁, q₁, hβ⟩ := hs s
    exact ⟨p₁, tmul q₁ p', by rw [hP_tmul, hβ, hp']⟩
  have huQ : IsBiunitary M S Q := by
    refine ⟨?_, hu.2⟩
    rw [isLeftUnitary_iff]
    intro q
    obtain ⟨q', s, hq'⟩ := isRightUnitary_iff.mp hu.2 q
    obtain ⟨p₁, q₁, hβ⟩ := hs s
    exact ⟨tmul q' p₁, q₁, by rw [hQ_tmul, hβ, hq']⟩
  have hθ : Function.Surjective C.theta := fun s ↦ by
    obtain ⟨p, q, hpq⟩ := hs s
    exact ⟨p ⊗ₛ q, hpq⟩
  have hφ : Function.Surjective C.phi := fun x ↦ by
    obtain ⟨q, p, rfl⟩ := exists_tmul x
    exact ⟨q ⊗ₛ p, rfl⟩
  exact StronglyMoritaEquiv.of_context C
    ((C.isUnitary_iff).mpr ⟨huP, huQ⟩) ((C.isSurjective_iff).mpr ⟨hθ, hφ⟩)

/-- **Talwar (1996, Theorem 5, general factorizable case)**: if $S$ and a surjectively defined
Morita semigroup $\mathcal{M}(S; P, Q; \beta)$ are both factorizable (without assuming that $P$ or
$Q$ is unitary), then $S$ and $\mathcal{M}(S; P, Q; \beta)$ are strongly Morita equivalent, via
the unitary sub-biacts $P' = S \bullet P$ and $Q' = Q \mathrel{<\!\!\bullet} S$. -/
theorem stronglyMoritaEquiv_of_isFactorizable {β : BiactPairing S P Q}
    (hS : IsFactorizable S) (hM : IsFactorizable (MoritaSemigroup β))
    (hs : IsSurjectivelyDefined β) :
    StronglyMoritaEquiv S (MoritaSemigroup β) := by
  rw [isSurjectivelyDefined_iff, BiactPairing.isSurjective_iff] at hs
  let M := MoritaSemigroup β
  let _instMP : SemigroupAction Mᵐᵒᵖ P := rightActP β
  have hP_tmul : ∀ (p : P) (q' : Q) (p' : P), p <• tmul q' p' = β p q' • p' :=
    rightActP_op_smul_tmul β
  let _instMQ : SemigroupAction M Q := leftActQ β
  have hQ_tmul : ∀ (q : Q) (p : P) (q' : Q), tmul q p • q' = q <• β p q' :=
    leftActQ_smul_tmul β
  let P' : Type w₁ := {p : P // ∃ (s : S) (p₀ : P), s • p₀ = p}
  let Q' : Type w₂ := {q : Q // ∃ (q₀ : Q) (s : S), q₀ <• s = q}
  have hP'_actM : ∀ (p : P) (m : M), ∃ (s : S) (p₀ : P), s • p₀ = p <• m := fun p m ↦
    MoritaSemigroup.inductionOn m fun q' p' ↦ ⟨β p q', p', (hP_tmul p q' p').symm⟩
  have hQ'_actM : ∀ (m : M) (q : Q), ∃ (q₀ : Q) (s : S), q₀ <• s = m • q := fun m q ↦
    MoritaSemigroup.inductionOn m fun q' p' ↦ ⟨q', β p' q, (hQ_tmul q' p' q).symm⟩
  let _instSP' : SemigroupAction S P' :=
    { smul := fun s p ↦ ⟨s • p.1, s, p.1, rfl⟩
      mul_smul := fun s₁ s₂ p ↦ Subtype.ext (mul_smul s₁ s₂ p.1) }
  let _instMP' : SemigroupAction Mᵐᵒᵖ P' :=
    { smul := fun m p ↦ ⟨p.1 <• m.unop, hP'_actM p.1 m.unop⟩
      mul_smul := fun m₁ m₂ p ↦ Subtype.ext (mul_smul m₁ m₂ p.1) }
  let _instCommP' : SMulCommClass S Mᵐᵒᵖ P' :=
    { smul_comm := fun s m p ↦ Subtype.ext (by
        induction m using MulOpposite.rec' with
        | h x =>
          refine MoritaSemigroup.inductionOn x fun q' p' ↦ ?_
          change s • (p.1 <• tmul q' p') = (s • p.1) <• tmul q' p'
          rw [hP_tmul, hP_tmul, BiactPairing.map_smul_left', mul_smul]) }
  let _instMQ' : SemigroupAction M Q' :=
    { smul := fun m q ↦ ⟨m • q.1, hQ'_actM m q.1⟩
      mul_smul := fun m₁ m₂ q ↦ Subtype.ext (mul_smul m₁ m₂ q.1) }
  let _instSQ' : SemigroupAction Sᵐᵒᵖ Q' :=
    { smul := fun s q ↦ ⟨q.1 <• s.unop, q.1, s.unop, rfl⟩
      mul_smul := fun s₁ s₂ q ↦ Subtype.ext (mul_smul s₁ s₂ q.1) }
  let _instCommQ' : SMulCommClass M Sᵐᵒᵖ Q' :=
    { smul_comm := fun m s q ↦ Subtype.ext (by
        refine MoritaSemigroup.inductionOn m fun q' p' ↦ ?_
        change tmul q' p' • (q.1 <• s.unop) = (tmul q' p' • q.1) <• s.unop
        rw [hQ_tmul, hQ_tmul, BiactPairing.map_smul_right']
        rw [MulOpposite.op_mul, mul_smul]) }
  let C : MoritaPairing S M P' Q' :=
    { theta := ActTensor.lift (fun p q ↦ β p.1 q.1) fun p m q ↦ by
        refine MoritaSemigroup.inductionOn m fun q' p' ↦ ?_
        change β (p.1 <• tmul q' p') q.1 = β p.1 (tmul q' p' • q.1)
        rw [hP_tmul, hQ_tmul, BiactPairing.map_smul_left', BiactPairing.map_smul_right']
      phi := ActTensor.lift (fun q p ↦ tmul q.1 p.1) fun q s p ↦ tmul_smul q.1 s p.1
      theta_smul := fun s x ↦ ActTensor.inductionOn x fun p q ↦ β.map_smul_left s p.1 q.1
      theta_op_smul := fun x s ↦ ActTensor.inductionOn x fun p q ↦ β.map_smul_right p.1 q.1 s
      phi_smul := fun m y ↦
        MoritaSemigroup.inductionOn m fun q₀ p₀ ↦
          ActTensor.inductionOn y fun q p ↦ by
            simp only [ActTensor.smul_tmul, ActTensor.lift_tmul]
            change tmul (tmul q₀ p₀ • q.1) p.1 = tmul q₀ p₀ * tmul q.1 p.1
            rw [hQ_tmul, tmul_mul_tmul_left]
      phi_op_smul := fun y m ↦
        MoritaSemigroup.inductionOn m fun q₀ p₀ ↦
          ActTensor.inductionOn y fun q p ↦ by
            simp only [ActTensor.tmul_op_smul, ActTensor.lift_tmul]
            change tmul q.1 (p.1 <• tmul q₀ p₀) = tmul q.1 p.1 * tmul q₀ p₀
            rw [hP_tmul, tmul_mul_tmul]
      theta_smul_eq_smul_phi := fun p q p' ↦ Subtype.ext (hP_tmul p.1 q.1 p'.1).symm
      op_smul_theta_eq_phi_smul := fun q' p q ↦ Subtype.ext (hQ_tmul q'.1 p.1 q.1).symm }
  have hθ_surj : Function.Surjective C.theta := by
    intro s
    obtain ⟨s₁, s₂₃, rfl⟩ := isFactorizable_iff.mp hS s
    obtain ⟨s₂, s₃, rfl⟩ := isFactorizable_iff.mp hS s₂₃
    obtain ⟨p, q, hpq⟩ := hs s₂
    refine ⟨⟨s₁ • p, s₁, p, rfl⟩ ⊗ₛ ⟨q <• s₃, q, s₃, rfl⟩, ?_⟩
    change β (s₁ • p) (q <• s₃) = s₁ * (s₂ * s₃)
    rw [BiactPairing.map_smul_left', BiactPairing.map_smul_right', hpq]
  have hφ_surj : Function.Surjective C.phi := by
    intro m
    obtain ⟨m₁₂, m₃, rfl⟩ := isFactorizable_iff.mp hM m
    obtain ⟨m₁, m₂, rfl⟩ := isFactorizable_iff.mp hM m₁₂
    obtain ⟨q₁, p₁, rfl⟩ := exists_tmul m₁
    obtain ⟨q₂, p₂, rfl⟩ := exists_tmul m₂
    obtain ⟨q₃, p₃, rfl⟩ := exists_tmul m₃
    refine ⟨⟨q₁ <• β p₁ q₂, q₁, β p₁ q₂, rfl⟩ ⊗ₛ ⟨β p₂ q₃ • p₃, β p₂ q₃, p₃, rfl⟩, ?_⟩
    change tmul (q₁ <• β p₁ q₂) (β p₂ q₃ • p₃) = (tmul q₁ p₁ * tmul q₂ p₂) * tmul q₃ p₃
    rw [tmul_mul_tmul_left q₁ p₁ q₂ p₂, tmul_mul_tmul]
  have hP'_left : IsLeftUnitary S P' := by
    rw [isLeftUnitary_iff]
    intro ⟨p, s, p₀, hp⟩
    obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
    refine ⟨s₁, ⟨s₂ • p₀, s₂, p₀, rfl⟩, Subtype.ext ?_⟩
    change s₁ • (s₂ • p₀) = p
    rw [← mul_smul, hp]
  have hQ'_right : IsRightUnitary S Q' := by
    rw [isRightUnitary_iff]
    intro ⟨q, q₀, s, hq⟩
    obtain ⟨s₁, s₂, rfl⟩ := isFactorizable_iff.mp hS s
    refine ⟨⟨q₀ <• s₁, q₀, s₁, rfl⟩, s₂, Subtype.ext ?_⟩
    change MulOpposite.op s₂ • (MulOpposite.op s₁ • q₀) = q
    rw [← mul_smul, ← MulOpposite.op_mul, hq]
  have hP'_right : IsRightUnitary M P' := by
    rw [isRightUnitary_iff]
    intro p
    obtain ⟨s, p', hp'⟩ := isLeftUnitary_iff.mp hP'_left p
    obtain ⟨x, hx⟩ := hθ_surj s
    obtain ⟨p₁, q₁, rfl⟩ := ActTensor.exists_tmul x
    refine ⟨p₁, tmul q₁.1 p'.1, Subtype.ext ?_⟩
    change p₁.1 <• tmul q₁.1 p'.1 = p.1
    have hx' : β p₁.1 q₁.1 = s := hx
    rw [hP_tmul, hx']
    exact congrArg Subtype.val hp'
  have hQ'_left : IsLeftUnitary M Q' := by
    rw [isLeftUnitary_iff]
    intro q
    obtain ⟨q', s, hq'⟩ := isRightUnitary_iff.mp hQ'_right q
    obtain ⟨x, hx⟩ := hθ_surj s
    obtain ⟨p₁, q₁, rfl⟩ := ActTensor.exists_tmul x
    refine ⟨tmul q'.1 p₁.1, q₁, Subtype.ext ?_⟩
    change tmul q'.1 p₁.1 • q₁.1 = q.1
    have hx' : β p₁.1 q₁.1 = s := hx
    rw [hQ_tmul, hx']
    exact congrArg Subtype.val hq'
  exact StronglyMoritaEquiv.of_context C
    ((C.isUnitary_iff).mpr ⟨⟨hP'_left, hP'_right⟩, ⟨hQ'_left, hQ'_right⟩⟩)
    ((C.isSurjective_iff).mpr ⟨hθ_surj, hφ_surj⟩)

end Actions

end MoritaSemigroup

end Talwar

/-! ### 5. Laan–Márki–Reimaa Theorem 5.9: Bijective Morita Contexts for Firm Semigroups -/

section BijectiveContext

namespace MoritaPairing

variable {S : Type u} {T : Type v} {P : Type w₁} {Q : Type w₂}
  [Semigroup S] [Semigroup T] [SemigroupAction S P] [SemigroupAction Tᵐᵒᵖ P]
  [SMulCommClass S Tᵐᵒᵖ P] [SemigroupAction T Q] [SemigroupAction Sᵐᵒᵖ Q]
  [SMulCommClass T Sᵐᵒᵖ Q]

/-- **Laan–Márki–Reimaa Theorem 5.9 (left half)**: in any Morita context
$(S, T, {}_S P_T, {}_T Q_S, \theta, \phi)$, if $S$ is firm, $Q$ is right $S$-unitary, and $\theta$
is surjective, then $\theta : P \otimes_T Q \to S$ is bijective. -/
theorem bijective_theta_of_isFirm (C : MoritaPairing S T P Q)
    (hS : IsFirm S) (hQ : IsRightUnitary S Q) (hθ : Function.Surjective C.theta) :
    Function.Bijective C.theta := by
  classical
  have hpre : ∀ s : S, ∃ p : P, ∃ q : Q, C.theta (p ⊗ₛ q) = s := by
    intro s
    obtain ⟨x, hx⟩ := hθ s
    obtain ⟨p, q, rfl⟩ := ActTensor.exists_tmul x
    exact ⟨p, q, hx⟩
  let f : S → S → ActTensor T P Q := fun s s' ↦
    ((hpre s).choose ⊗ₛ (hpre s).choose_spec.choose : ActTensor T P Q) <• s'
  have hf_eq : ∀ (p : P) (q : Q) (s' : S), f (C.theta (p ⊗ₛ q)) s' = (p ⊗ₛ q) <• s' := by
    intro p q s'
    let p₀ : P := (hpre (C.theta (p ⊗ₛ q))).choose
    let q₀ : Q := (hpre (C.theta (p ⊗ₛ q))).choose_spec.choose
    have h₀ : C.theta (p₀ ⊗ₛ q₀) = C.theta (p ⊗ₛ q) :=
      (hpre (C.theta (p ⊗ₛ q))).choose_spec.choose_spec
    obtain ⟨p₃, q₃, h₃⟩ := hpre s'
    calc f (C.theta (p ⊗ₛ q)) s'
        = (p₀ ⊗ₛ q₀) <• C.theta (p₃ ⊗ₛ q₃) := by rw [h₃]
      _ = p₀ ⊗ₛ (q₀ <• C.theta (p₃ ⊗ₛ q₃)) := ActTensor.tmul_op_smul p₀ q₀ _
      _ = p₀ ⊗ₛ (C.phi (q₀ ⊗ₛ p₃) • q₃) := by rw [C.op_smul_theta_eq_phi_smul]
      _ = (p₀ <• C.phi (q₀ ⊗ₛ p₃)) ⊗ₛ q₃ := (ActTensor.tmul_smul p₀ _ q₃).symm
      _ = (C.theta (p₀ ⊗ₛ q₀) • p₃) ⊗ₛ q₃ := by rw [← C.theta_smul_eq_smul_phi]
      _ = (C.theta (p ⊗ₛ q) • p₃) ⊗ₛ q₃ := by rw [h₀]
      _ = (p <• C.phi (q ⊗ₛ p₃)) ⊗ₛ q₃ := by rw [C.theta_smul_eq_smul_phi]
      _ = p ⊗ₛ (C.phi (q ⊗ₛ p₃) • q₃) := ActTensor.tmul_smul p _ q₃
      _ = p ⊗ₛ (q <• C.theta (p₃ ⊗ₛ q₃)) := by rw [← C.op_smul_theta_eq_phi_smul]
      _ = (p ⊗ₛ q) <• s' := by rw [← ActTensor.tmul_op_smul, h₃]
  have hf_bal : ∀ (s r s' : S), f (s <• r) s' = f s (r • s') := by
    intro s r s'
    obtain ⟨p, q, hpq⟩ := hpre s
    have hsr : C.theta (p ⊗ₛ (q <• r)) = s * r := by
      rw [← ActTensor.tmul_op_smul, C.theta_op_smul, hpq]
    calc f (s * r) s' = (p ⊗ₛ (q <• r)) <• s' := by rw [← hsr, hf_eq]
      _ = p ⊗ₛ ((q <• r) <• s') := ActTensor.tmul_op_smul p (q <• r) s'
      _ = p ⊗ₛ (q <• (r * s')) := by
          congr 1
          rw [← mul_smul, ← MulOpposite.op_mul]
      _ = (p ⊗ₛ q) <• (r * s') := (ActTensor.tmul_op_smul p q (r * s')).symm
      _ = f s (r * s') := by rw [← hpq, hf_eq]
  let ψ : ActTensor S S S → ActTensor T P Q := ActTensor.lift f hf_bal
  refine ⟨fun x y hxy ↦ ?_, hθ⟩
  obtain ⟨p, q, rfl⟩ := ActTensor.exists_tmul x
  obtain ⟨p', q', rfl⟩ := ActTensor.exists_tmul y
  obtain ⟨q₀, s, hq⟩ := isRightUnitary_iff.mp hQ q
  obtain ⟨q₀', s', hq'⟩ := isRightUnitary_iff.mp hQ q'
  have ha : ActTensor.mulMap S (C.theta (p ⊗ₛ q₀) ⊗ₛ s) = C.theta (p ⊗ₛ q) := by
    rw [ActTensor.mulMap_tmul, ← C.theta_op_smul, ActTensor.tmul_op_smul, hq]
  have hb : ActTensor.mulMap S (C.theta (p' ⊗ₛ q₀') ⊗ₛ s') = C.theta (p' ⊗ₛ q') := by
    rw [ActTensor.mulMap_tmul, ← C.theta_op_smul, ActTensor.tmul_op_smul, hq']
  have hab : (C.theta (p ⊗ₛ q₀) ⊗ₛ s : ActTensor S S S) = C.theta (p' ⊗ₛ q₀') ⊗ₛ s' :=
    (isFirm_iff.mp hS).1 (ha.trans (hxy.trans hb.symm))
  calc (p ⊗ₛ q : ActTensor T P Q) = (p ⊗ₛ q₀) <• s := by rw [ActTensor.tmul_op_smul, hq]
    _ = ψ (C.theta (p ⊗ₛ q₀) ⊗ₛ s) := (hf_eq p q₀ s).symm
    _ = ψ (C.theta (p' ⊗ₛ q₀') ⊗ₛ s') := congrArg ψ hab
    _ = (p' ⊗ₛ q₀') <• s' := hf_eq p' q₀' s'
    _ = p' ⊗ₛ q' := by rw [ActTensor.tmul_op_smul, hq']

/-- **Laan–Márki–Reimaa Theorem 5.9 (right half)**: in any Morita context
$(S, T, {}_S P_T, {}_T Q_S, \theta, \phi)$, if $T$ is firm, $P$ is right $T$-unitary, and $\phi$
is surjective, then $\phi : Q \otimes_S P \to T$ is bijective. -/
theorem bijective_phi_of_isFirm (C : MoritaPairing S T P Q)
    (hT : IsFirm T) (hP : IsRightUnitary T P) (hφ : Function.Surjective C.phi) :
    Function.Bijective C.phi := by
  rw [← symm_theta]
  exact C.symm.bijective_theta_of_isFirm hT hP (by rwa [symm_theta])

/-- In any unitary surjective Morita context between firm semigroups $S$ and $T$, both context
homomorphisms $\theta : P \otimes_T Q \to S$ and $\phi : Q \otimes_S P \to T$ are bijective. -/
theorem bijective_of_isFirm (C : MoritaPairing S T P Q)
    (hS : IsFirm S) (hT : IsFirm T) (hu : C.IsUnitary) (hs : C.IsSurjective) :
    Function.Bijective C.theta ∧ Function.Bijective C.phi := by
  rw [isSurjective_iff] at hs
  exact ⟨C.bijective_theta_of_isFirm hS hu.isBiunitary_right.isRightUnitary hs.1,
    C.bijective_phi_of_isFirm hT hu.isBiunitary_left.isRightUnitary hs.2⟩

/-- When $S$ is firm, $Q$ is right $S$-unitary, and $\theta$ is surjective, the left Morita
semigroup homomorphism `C.thetaHom` is a semigroup isomorphism. -/
@[expose] noncomputable def thetaMulEquivOfIsFirm (C : MoritaPairing S T P Q)
    (hS : IsFirm S) (hQ : IsRightUnitary S Q) (hθ : Function.Surjective C.theta) :
    MoritaSemigroup C.leftPairing ≃* S :=
  _root_.MulEquiv.ofBijective C.thetaHom <| by
    have hbij := C.bijective_theta_of_isFirm hS hQ hθ
    have hfun : (C.thetaHom : MoritaSemigroup C.leftPairing → S) =
        C.theta ∘ MoritaSemigroup.equivActTensor C.leftPairing := by
      funext x
      rw [Function.comp_apply, MoritaSemigroup.equivActTensor_apply, thetaHom_apply]
    rw [hfun]
    exact hbij.comp (MoritaSemigroup.equivActTensor C.leftPairing).bijective

@[simp, grind =] theorem thetaMulEquivOfIsFirm_apply (C : MoritaPairing S T P Q)
    (hS : IsFirm S) (hQ : IsRightUnitary S Q) (hθ : Function.Surjective C.theta)
    (x : MoritaSemigroup C.leftPairing) :
    C.thetaMulEquivOfIsFirm hS hQ hθ x = C.theta x.toTensor := by
  change C.thetaHom x = C.theta x.toTensor
  exact C.thetaHom_apply x

/-- When $T$ is firm, $P$ is right $T$-unitary, and $\phi$ is surjective, the right Morita
semigroup homomorphism `C.phiHom` is a semigroup isomorphism. -/
@[expose] noncomputable def phiMulEquivOfIsFirm (C : MoritaPairing S T P Q)
    (hT : IsFirm T) (hP : IsRightUnitary T P) (hφ : Function.Surjective C.phi) :
    MoritaSemigroup C.rightPairing ≃* T :=
  _root_.MulEquiv.ofBijective C.phiHom <| by
    have hbij := C.bijective_phi_of_isFirm hT hP hφ
    have hfun : (C.phiHom : MoritaSemigroup C.rightPairing → T) =
        C.phi ∘ MoritaSemigroup.equivActTensor C.rightPairing := by
      funext x
      rw [Function.comp_apply, MoritaSemigroup.equivActTensor_apply, phiHom_apply]
    rw [hfun]
    exact hbij.comp (MoritaSemigroup.equivActTensor C.rightPairing).bijective

@[simp, grind =] theorem phiMulEquivOfIsFirm_apply (C : MoritaPairing S T P Q)
    (hT : IsFirm T) (hP : IsRightUnitary T P) (hφ : Function.Surjective C.phi)
    (x : MoritaSemigroup C.rightPairing) :
    C.phiMulEquivOfIsFirm hT hP hφ x = C.phi x.toTensor := by
  change C.phiHom x = C.phi x.toTensor
  exact C.phiHom_apply x

end MoritaPairing

namespace StronglyMoritaEquiv

/-- **Laan–Márki–Reimaa Theorem 5.9**: if two firm semigroups $S$ and $T$ are strongly Morita
equivalent, then they are connected by a unitary Morita context $(S, T, P, Q, \theta, \phi)$ whose
context maps $\theta$ and $\phi$ are both bijective. -/
theorem exists_bijective_context_of_isFirm {S : Type u} {T : Type v} [Semigroup S] [Semigroup T]
    (hS : IsFirm S) (hT : IsFirm T) (h : StronglyMoritaEquiv S T) :
    ∃ (P Q : Type (max u v)) (_ : SemigroupAction S P) (_ : SemigroupAction Tᵐᵒᵖ P)
      (_ : SMulCommClass S Tᵐᵒᵖ P) (_ : SemigroupAction T Q) (_ : SemigroupAction Sᵐᵒᵖ Q)
      (_ : SMulCommClass T Sᵐᵒᵖ Q) (C : MoritaPairing S T P Q),
      C.IsUnitary ∧ Function.Bijective C.theta ∧ Function.Bijective C.phi := by
  rw [stronglyMoritaEquiv_def] at h
  rcases h with ⟨P, Q, i1, i2, i3, i4, i5, i6, C, hu, hs⟩
  obtain ⟨hθ, hφ⟩ := C.bijective_of_isFirm hS hT hu hs
  exact ⟨P, Q, i1, i2, i3, i4, i5, i6, C, hu, hθ, hφ⟩

end StronglyMoritaEquiv

end BijectiveContext

/-! ### 6. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

namespace FourEltSemigroup

/-- The four-element factorizable non-firm semigroup $S_4$ is strongly Morita equivalent to its
firm self-tensor product $S_4 \otimes_{S_4} S_4$. -/
theorem stronglyMoritaEquiv_actTensorSelf :
    StronglyMoritaEquiv FourEltSemigroup
      (ActTensor FourEltSemigroup FourEltSemigroup FourEltSemigroup) :=
  isFactorizable.stronglyMoritaEquiv_actTensorSelf

/-- Witness separating firmness from factorizability in Morita contexts: for $S_4$ (factorizable,
non-firm) and $S_4 \otimes_{S_4} S_4$ (firm), the canonical unitary surjective Morita context
`ActTensor.moritaPairingSelf FourEltSemigroup` has bijective $\phi$ while $\theta$ fails to be
injective. -/
theorem moritaPairingSelf_bijective_phi_and_not_injective_theta :
    (ActTensor.moritaPairingSelf FourEltSemigroup).IsUnitary ∧
      (ActTensor.moritaPairingSelf FourEltSemigroup).IsSurjective ∧
      Function.Bijective (ActTensor.moritaPairingSelf FourEltSemigroup).phi ∧
      ¬ Function.Injective (ActTensor.moritaPairingSelf FourEltSemigroup).theta := by
  refine ⟨ActTensor.moritaPairingSelf_isUnitary isFactorizable,
    ActTensor.moritaPairingSelf_isSurjective isFactorizable,
    ActTensor.moritaPairingSelf_bijective_phi FourEltSemigroup, fun hinj ↦ ?_⟩
  have hcomp := ActTensor.moritaPairingSelf_thetaHom_comp isFactorizable
  have hθHom : Function.Injective (ActTensor.moritaPairingSelf FourEltSemigroup).thetaHom := by
    intro x y hxy
    rw [MoritaPairing.thetaHom_apply, MoritaPairing.thetaHom_apply] at hxy
    exact MoritaSemigroup.ext (hinj hxy)
  have hmul : Function.Injective (ActTensor.mulMapHom FourEltSemigroup) := by
    rw [← hcomp]
    exact hθHom.comp (ActTensor.moritaPairingSelfLeftMulEquiv isFactorizable).symm.injective
  exact not_injective_mulMapHom hmul

end FourEltSemigroup

/-- Concrete `[Nontrivial]` witness of Laan–Márki–Reimaa Theorem 5.9: the nontrivial firm
semigroups $\mathbb{Z}/2\mathbb{Z}$ and $\mathcal{M}(\mathbb{Z}/2\mathbb{Z}, \mathrm{Bool},
\mathrm{Bool}, \delta)$ admit a unitary Morita context with bijective $\theta$ and $\phi$. -/
theorem exists_bijective_moritaContext_zmod2 :
    let p : Bool → Bool → ZMod 2 := fun v u ↦ if v = u then 1 else 0
    ∃ (P Q : Type) (_ : SemigroupAction (ZMod 2) P)
      (_ : SemigroupAction (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p)ᵐᵒᵖ P)
      (_ : SMulCommClass (ZMod 2) (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p)ᵐᵒᵖ P)
      (_ : SemigroupAction (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) Q)
      (_ : SemigroupAction (ZMod 2)ᵐᵒᵖ Q)
      (_ : SMulCommClass (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) (ZMod 2)ᵐᵒᵖ Q)
      (C : MoritaPairing (ZMod 2) (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) P Q),
      C.IsUnitary ∧ Function.Bijective C.theta ∧ Function.Bijective C.phi := by
  intro p
  have hM_wlu : HasWeakLocalUnits (_root_.Semigroup.ReesMatrix (ZMod 2) Bool Bool p) := by
    rw [hasWeakLocalUnits_iff]
    intro ⟨u, s, v⟩
    refine ⟨⟨u, 1, u⟩, ⟨v, 1, v⟩, ?_, ?_⟩
    · apply _root_.Semigroup.ReesMatrix.ext <;>
        simp [_root_.Semigroup.ReesMatrix.mk_mul_mk, p]
    · apply _root_.Semigroup.ReesMatrix.ext <;>
        simp [_root_.Semigroup.ReesMatrix.mk_mul_mk, p]
  exact StronglyMoritaEquiv.exists_bijective_context_of_isFirm
    (Monoid.isFirm (ZMod 2)) hM_wlu.isFirm stronglyMoritaEquiv_zmod2_reesMatrix_bool

end Witnesses

end Semigroup

end PaperLib
