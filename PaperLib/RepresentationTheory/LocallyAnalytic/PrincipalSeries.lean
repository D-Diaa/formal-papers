module

public import PaperLib.RepresentationTheory.LocallyAnalytic.AmalgamatedSum
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Additive Character Extensions, Parabolic Coinduction, and Unipotent Torus Representations

This module develops branched and combined $\mathcal{L}$-invariant additive characters, rank-two and
multi-directional additive character extensions of linear characters, algebraic parabolic
coinduction of these extensions from a subgroup $P \le G$, and unipotent and $\chi$-twisted
$\mathcal{L}$-invariant representations of the split rank-two torus $R^\times \times R^\times$.

## Main declarations

* `Representation.branchedLogAddChar`, `Representation.combinedLogAddChar`: branched and combined
  $\mathcal{L}$-invariant additive characters `Additive K →+ E`.
* `Representation.addCharExtRep`, `Representation.addCharExtInl`, `Representation.addCharExtPrj`,
  `Representation.isShortExact_addCharExt`, `Representation.exists_retraction_addCharExtInl_iff`:
  rank-two additive character extension $E_{\chi, \psi}$, its short exact sequence, and the
  splitting criterion $E_{\chi, \psi}$ splits iff $\psi = 0$.
* `Representation.multiAddCharExtRep`, `Representation.multiAddCharExtInl`,
  `Representation.multiAddCharExtPrj`, `Representation.multiAddCharExtDirInl`,
  `Representation.isShortExact_multiAddCharExt`, `Representation.multiAddCharExtTwistEquiv`,
  `Representation.multiAddCharExtSingletonEquiv`: multi-directional additive character extension
  $E_{\chi, (\psi_\tau)_{\tau \in S}}$ on $E \times \bigoplus_{\tau \in S} E$, short exactness,
  character-twist tensor equivalence, and singleton specialization.
* `Representation.coindAddCharExtInl`, `Representation.coindAddCharExtPrj`,
  `Representation.coindMultiAddCharExtInl`, `Representation.coindMultiAddCharExtPrj`,
  `Representation.coindAddCharExtInl_injective`, `Representation.ker_coindAddCharExtPrj_eq_range`,
  `Representation.coindMultiAddCharExtInl_injective`,
  `Representation.ker_coindMultiAddCharExtPrj_eq_range`: parabolically coinduced maps and their
  left exactness.
* `Representation.torusRootRatioHom`, `Representation.torusBranchedLogAddChar`,
  `Representation.unipotentLInvTorusRep`, `Representation.twistedLInvTorusRep`,
  `Representation.singleLInvTorusRep`, `Representation.twistedLInvTorusRepEquiv`,
  `Representation.unipotentLInvTorusSingletonEquiv`: $\mathcal{L}$-invariant torus representations
  $\psi(\underline{\mathcal{L}}_S)$, $\chi \otimes_E \psi(\underline{\mathcal{L}}_S)$, and
  $\psi(\mathcal{L}_\sigma)$ on $R^\times \times R^\times$.
* `Representation.multiAddCharExtAmalgamatedEquiv`,
  `Representation.twistedLInvTorusAmalgamatedEquiv`,
  `Representation.exists_two_card_nonsplit_amalgamatedPushout`: amalgamated pushout isomorphisms
  $\bigoplus_{\tau \in S, \chi} E_{\chi, \psi_\tau} \simeq_{E[M]} E_{\chi, (\psi_\tau)}$ and
  two-directional non-split pushout witnesses over any nontrivial commutative ring $E$.
-/

public section

open scoped TensorProduct
open DirectSum

namespace Representation

/-! ### Branched and combined $\mathcal{L}$-invariant additive characters -/

section BranchedLogAddChar

variable {ι K E : Type*} [Monoid K] [CommRing E]
  (ψ_p : ι → (Additive K →+ E)) (ψ_ur : Additive K →+ E)

/-- Branched $\mathcal{L}$-invariant logarithm character $\log_{\sigma, \mathcal{L}} =
\psi_{\sigma, p} + \mathcal{L}\,\psi_{\mathrm{ur}} : \mathrm{Additive}(K) \to+ E$ attached to a
monoid `K`, index `σ : ι`, and scalar `L : E`. -/
def branchedLogAddChar (σ : ι) (L : E) : Additive K →+ E := ψ_p σ + L • ψ_ur

lemma branchedLogAddChar_def (σ : ι) (L : E) :
    branchedLogAddChar ψ_p ψ_ur σ L = ψ_p σ + L • ψ_ur := by rw [branchedLogAddChar]

@[simp, grind =] lemma branchedLogAddChar_apply (σ : ι) (L : E) (x : Additive K) :
    branchedLogAddChar ψ_p ψ_ur σ L x = ψ_p σ x + L * ψ_ur x := by
  rw [branchedLogAddChar_def, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]

@[simp, grind =] lemma branchedLogAddChar_zero (σ : ι) :
    branchedLogAddChar ψ_p ψ_ur σ 0 = ψ_p σ := by
  rw [branchedLogAddChar_def, zero_smul, add_zero]

/-- Combined $\mathcal{L}$-invariant additive character
$\sum_{\sigma \in S} \mathcal{L}_\sigma \psi_{\sigma, p} + \psi_{\mathrm{ur}} :
\mathrm{Additive}(K) \to+ E$ over a finite subset `S : Finset ι`. -/
def combinedLogAddChar (S : Finset ι) (L : ι → E) : Additive K →+ E :=
  (∑ σ ∈ S, L σ • ψ_p σ) + ψ_ur

lemma combinedLogAddChar_def (S : Finset ι) (L : ι → E) :
    combinedLogAddChar ψ_p ψ_ur S L = (∑ σ ∈ S, L σ • ψ_p σ) + ψ_ur := by rw [combinedLogAddChar]

@[simp, grind =] lemma combinedLogAddChar_apply (S : Finset ι) (L : ι → E) (x : Additive K) :
    combinedLogAddChar ψ_p ψ_ur S L x = (∑ σ ∈ S, L σ * ψ_p σ x) + ψ_ur x := by
  rw [combinedLogAddChar_def, AddMonoidHom.add_apply]
  congr 1
  induction S using Finset.cons_induction with
  | empty => simp
  | cons σ T hσ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, AddMonoidHom.add_apply, AddMonoidHom.smul_apply,
      smul_eq_mul, ih]

@[simp, grind =] lemma combinedLogAddChar_empty (L : ι → E) :
    combinedLogAddChar ψ_p ψ_ur ∅ L = ψ_ur := by
  rw [combinedLogAddChar_def, Finset.sum_empty, zero_add]

@[simp, grind =] lemma combinedLogAddChar_singleton (σ : ι) (L : ι → E) :
    combinedLogAddChar ψ_p ψ_ur {σ} L = L σ • ψ_p σ + ψ_ur := by
  rw [combinedLogAddChar_def, Finset.sum_singleton]

end BranchedLogAddChar

/-! ### Rank-two additive character extensions and splitting criterion -/

section AddCharExt

variable {M E : Type*} [Monoid M] [CommRing E]

/-- Rank-two additive character extension $E_{\chi, \psi}$ of a monoid `M` over a commutative ring
`E`: `m` acts on `E × E` by `(x, y) ↦ (χ(m)(x + ψ(m)y), χ(m)y)`. -/
def addCharExtRep (χ : M →* Eˣ) (ψ : Additive M →+ E) : Representation E M (E × E) where
  toFun m :=
    { toFun p := ((χ m : E) * (p.1 + ψ (Additive.ofMul m) * p.2), (χ m : E) * p.2)
      map_add' p q := Prod.ext (by dsimp; ring) (mul_add (χ m : E) p.2 q.2)
      map_smul' c p := Prod.ext (by dsimp; ring) (by dsimp; ring) }
  map_one' := LinearMap.ext fun p ↦ by ext <;> simp
  map_mul' m₁ m₂ := LinearMap.ext fun p ↦ by
    ext
    · change (χ (m₁ * m₂) : E) * (p.1 + ψ (Additive.ofMul (m₁ * m₂)) * p.2) =
        (χ m₁ : E) * ((χ m₂ : E) * (p.1 + ψ (Additive.ofMul m₂) * p.2) +
          ψ (Additive.ofMul m₁) * ((χ m₂ : E) * p.2))
      rw [map_mul, Units.val_mul, ofMul_mul, map_add]; ring
    · change (χ (m₁ * m₂) : E) * p.2 = (χ m₁ : E) * ((χ m₂ : E) * p.2)
      rw [map_mul, Units.val_mul, mul_assoc]

@[simp, grind =] lemma addCharExtRep_apply (χ : M →* Eˣ) (ψ : Additive M →+ E)
    (m : M) (p : E × E) :
    addCharExtRep χ ψ m p =
      ((χ m : E) * (p.1 + ψ (Additive.ofMul m) * p.2), (χ m : E) * p.2) := by
  rw [addCharExtRep]; rfl

@[simp, grind =] lemma charTwist_addCharExtRep (χ₁ χ₂ : M →* Eˣ) (ψ : Additive M →+ E) :
    charTwist χ₁ (addCharExtRep χ₂ ψ) = addCharExtRep (χ₁ * χ₂) ψ :=
  MonoidHom.ext fun m ↦ LinearMap.ext fun p ↦ Prod.ext (by simp [mul_assoc]) (by simp [mul_assoc])

@[grind =] lemma charTwist_addCharExtRep_one (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    charTwist χ (addCharExtRep 1 ψ) = addCharExtRep χ ψ := by
  rw [charTwist_addCharExtRep, mul_one χ]

/-- Canonical `M`-intertwining subrepresentation inclusion $\iota_{\chi, \psi} : \chi \to
E_{\chi, \psi}$, $x \mapsto (x, 0)$. -/
def addCharExtInl (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    (ofLinearCharacter χ).IntertwiningMap (addCharExtRep χ ψ) :=
  ⟨LinearMap.inl E E E, fun m ↦ LinearMap.ext fun x ↦ by ext <;> simp [ofLinearCharacter_apply]⟩

lemma addCharExtInl_def (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    (addCharExtInl χ ψ).toLinearMap = LinearMap.inl E E E := by rw [addCharExtInl]

@[simp, grind =] lemma addCharExtInl_apply (χ : M →* Eˣ) (ψ : Additive M →+ E) (x : E) :
    addCharExtInl χ ψ x = (x, 0) := by
  change (addCharExtInl χ ψ).toLinearMap x = _; rw [addCharExtInl_def]; rfl

/-- Canonical `M`-intertwining quotient projection $\pi_{\chi, \psi} : E_{\chi, \psi} \to \chi$,
$(x, y) \mapsto y$. -/
def addCharExtPrj (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    (addCharExtRep χ ψ).IntertwiningMap (ofLinearCharacter χ) :=
  ⟨LinearMap.snd E E E, fun m ↦ LinearMap.ext fun p ↦ by simp [ofLinearCharacter_apply]⟩

lemma addCharExtPrj_def (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    (addCharExtPrj χ ψ).toLinearMap = LinearMap.snd E E E := by rw [addCharExtPrj]

@[simp, grind =] lemma addCharExtPrj_apply (χ : M →* Eˣ) (ψ : Additive M →+ E) (p : E × E) :
    addCharExtPrj χ ψ p = p.2 := by
  change (addCharExtPrj χ ψ).toLinearMap p = _; rw [addCharExtPrj_def]; rfl

/-- Short exactness of $0 \to \chi \xrightarrow{\iota_{\chi, \psi}} E_{\chi, \psi}
\xrightarrow{\pi_{\chi, \psi}} \chi \to 0$. -/
theorem isShortExact_addCharExt (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    IntertwiningMap.IsShortExact (addCharExtInl χ ψ) (addCharExtPrj χ ψ) := by
  rw [IntertwiningMap.isShortExact_iff, addCharExtInl_def, addCharExtPrj_def]
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(0, y), addCharExtPrj_apply χ ψ (0, y)⟩,
    (LinearMap.range_inl E E E).symm⟩
  rw [addCharExtInl_apply, addCharExtInl_apply] at h
  exact congrArg Prod.fst h

/-- Canonical `M`-representation equivalence $\chi \otimes_E E_{1, \psi} \simeq_{E[M]}
E_{\chi, \psi}$ sending $c \otimes (x, y) \mapsto (c x, c y)$. -/
noncomputable def addCharExtTwistEquiv (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    ((ofLinearCharacter χ).tprod (addCharExtRep 1 ψ)).Equiv (addCharExtRep χ ψ) :=
  .mk (tprodEquivCharTwist χ (addCharExtRep 1 ψ)).toLinearEquiv fun m ↦ by
    rw [← charTwist_addCharExtRep_one χ ψ]
    exact (tprodEquivCharTwist χ (addCharExtRep 1 ψ)).toIntertwiningMap.isIntertwining' m

lemma addCharExtTwistEquiv_def (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    (addCharExtTwistEquiv χ ψ).toLinearMap =
      (_root_.TensorProduct.lid E (E × E)).toLinearMap := by
  rw [addCharExtTwistEquiv]
  exact toLinearMap_tprodEquivCharTwist χ (addCharExtRep 1 ψ)

@[simp, grind =] lemma addCharExtTwistEquiv_tmul (χ : M →* Eˣ) (ψ : Additive M →+ E)
    (c : E) (p : E × E) :
    addCharExtTwistEquiv χ ψ (c ⊗ₜ[E] p) = c • p := by
  change (addCharExtTwistEquiv χ ψ).toLinearMap (c ⊗ₜ[E] p) = c • p
  rw [addCharExtTwistEquiv_def, LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul]

@[simp, grind =] lemma addCharExtTwistEquiv_symm_apply (χ : M →* Eˣ) (ψ : Additive M →+ E)
    (p : E × E) :
    (addCharExtTwistEquiv χ ψ).symm p = (1 : E) ⊗ₜ[E] p := by
  rw [addCharExtTwistEquiv]
  exact tprodEquivCharTwist_symm_apply χ (addCharExtRep 1 ψ) p

/-- Splitting criterion for rank-two additive character extensions: $\iota_{\chi, \psi} : \chi \to
E_{\chi, \psi}$ admits an `M`-intertwining retraction $r$ with $r \circ \iota_{\chi, \psi} =
\mathrm{id}_\chi$ if and only if $\psi = 0$. -/
theorem exists_retraction_addCharExtInl_iff (χ : M →* Eˣ) (ψ : Additive M →+ E) :
    (∃ r : (addCharExtRep χ ψ).IntertwiningMap (ofLinearCharacter χ),
      r.comp (addCharExtInl χ ψ) = IntertwiningMap.id _) ↔ ψ = 0 := by
  refine ⟨fun ⟨r, hr⟩ ↦ AddMonoidHom.ext fun a ↦ ?_, fun hψ ↦ ?_⟩
  · let m : M := Additive.toMul a
    have hm : Additive.ofMul m = a := ofMul_toMul a
    have hr1 : r (1, 0) = 1 := by simpa using DFunLike.congr_fun hr (1 : E)
    have hact : addCharExtRep χ ψ m (0, 1) =
        ((χ m : E) * ψ a) • ((1 : E), (0 : E)) + (χ m : E) • ((0 : E), (1 : E)) := by
      ext <;> simp [hm]
    have heq : (χ m : E) * r (0, 1) = (χ m : E) * ψ a + (χ m : E) * r (0, 1) := by
      calc (χ m : E) * r (0, 1)
          = ofLinearCharacter χ m (r (0, 1)) := (ofLinearCharacter_apply χ m (r (0, 1))).symm
        _ = r (addCharExtRep χ ψ m (0, 1)) :=
            (LinearMap.congr_fun (r.isIntertwining' m) (0, 1)).symm
        _ = r (((χ m : E) * ψ a) • ((1 : E), (0 : E)) + (χ m : E) • ((0 : E), (1 : E))) := by
            rw [hact]
        _ = (χ m : E) * ψ a + (χ m : E) * r (0, 1) := by
            rw [map_add, map_smul, map_smul, hr1, smul_eq_mul, mul_one, smul_eq_mul]
    have hmul : (χ m : E) * ψ a = 0 := by
      have hsub := congrArg (fun x : E ↦ x - (χ m : E) * r (0, 1)) heq.symm
      rwa [add_sub_cancel_right, sub_self] at hsub
    have hinv : (((χ m)⁻¹ : Eˣ) : E) * ((χ m : E) * ψ a) = 0 := by rw [hmul, mul_zero]
    rwa [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul] at hinv
  · subst hψ
    refine ⟨⟨LinearMap.fst E E E, fun m ↦ LinearMap.ext fun p ↦ by simp [ofLinearCharacter_apply]⟩,
      ?_⟩
    apply IntertwiningMap.ext; apply LinearMap.ext; intro x; rfl

end AddCharExt

/-! ### Multi-directional additive character extensions -/

section MultiAddCharExt

variable {ι M E : Type*} [Monoid M] [CommRing E]

/-- Multi-directional additive character extension $E_{\chi, (\psi_\tau)_{\tau \in S}}$ of a monoid
`M` on $E \times \bigoplus_{\tau \in S} E$ attached to `χ : M →* Eˣ`, `S : Finset ι`, and
`ψ : ι → (Additive M →+ E)`. -/
def multiAddCharExtRep (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    Representation E M (E × (⨁ _ : S, E)) where
  toFun m :=
    { toFun p :=
        ((χ m : E) * (p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * p.2 τ), (χ m : E) • p.2)
      map_add' p q := by
        refine Prod.ext ?_ (smul_add (χ m : E) p.2 q.2)
        have hsum : (∑ τ : S, ψ τ.1 (Additive.ofMul m) * (p.2 + q.2) τ) =
            (∑ τ : S, ψ τ.1 (Additive.ofMul m) * p.2 τ) +
              (∑ τ : S, ψ τ.1 (Additive.ofMul m) * q.2 τ) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun τ _ ↦ by rw [DirectSum.add_apply, mul_add]
        change (χ m : E) * ((p.1 + q.1) + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * (p.2 + q.2) τ) =
          (χ m : E) * (p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * p.2 τ) +
            (χ m : E) * (q.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * q.2 τ)
        rw [hsum]; ring
      map_smul' c p := by
        refine Prod.ext ?_ (smul_comm (χ m : E) c p.2)
        have hsum : (∑ τ : S, ψ τ.1 (Additive.ofMul m) * (c • p.2) τ) =
            c * (∑ τ : S, ψ τ.1 (Additive.ofMul m) * p.2 τ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ ↦ by rw [DirectSum.smul_apply, smul_eq_mul]; ring
        change (χ m : E) * (c * p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * (c • p.2) τ) =
          c * ((χ m : E) * (p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * p.2 τ))
        rw [hsum]; ring }
  map_one' := LinearMap.ext fun p ↦ by ext <;> simp
  map_mul' m₁ m₂ := LinearMap.ext fun p ↦ by
    refine Prod.ext ?_ ?_
    · change (χ (m₁ * m₂) : E) * (p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul (m₁ * m₂)) * p.2 τ) =
        (χ m₁ : E) * ((χ m₂ : E) * (p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m₂) * p.2 τ) +
          ∑ τ : S, ψ τ.1 (Additive.ofMul m₁) * ((χ m₂ : E) • p.2) τ)
      have h₁ : (∑ τ : S, ψ τ.1 (Additive.ofMul m₁) * ((χ m₂ : E) • p.2) τ) =
          (χ m₂ : E) * ∑ τ : S, ψ τ.1 (Additive.ofMul m₁) * p.2 τ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ by rw [DirectSum.smul_apply, smul_eq_mul]; ring
      have h₂ : (∑ τ : S, ψ τ.1 (Additive.ofMul (m₁ * m₂)) * p.2 τ) =
          (∑ τ : S, ψ τ.1 (Additive.ofMul m₁) * p.2 τ) +
            (∑ τ : S, ψ τ.1 (Additive.ofMul m₂) * p.2 τ) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ ↦ by rw [ofMul_mul, map_add, add_mul]
      rw [map_mul, Units.val_mul, h₁, h₂]; ring
    · change (χ (m₁ * m₂) : E) • p.2 = (χ m₁ : E) • ((χ m₂ : E) • p.2)
      rw [map_mul, Units.val_mul, mul_smul]

@[simp, grind =] lemma multiAddCharExtRep_apply (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (m : M) (p : E × (⨁ _ : S, E)) :
    multiAddCharExtRep χ S ψ m p =
      ((χ m : E) * (p.1 + ∑ τ : S, ψ τ.1 (Additive.ofMul m) * p.2 τ), (χ m : E) • p.2) := by
  rw [multiAddCharExtRep]; rfl

@[simp, grind =] lemma charTwist_multiAddCharExtRep (χ₁ χ₂ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) :
    charTwist χ₁ (multiAddCharExtRep χ₂ S ψ) = multiAddCharExtRep (χ₁ * χ₂) S ψ :=
  MonoidHom.ext fun m ↦ LinearMap.ext fun p ↦ Prod.ext (by simp [mul_assoc]) (by simp [mul_smul])

@[grind =] lemma charTwist_multiAddCharExtRep_one (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) :
    charTwist χ (multiAddCharExtRep 1 S ψ) = multiAddCharExtRep χ S ψ := by
  rw [charTwist_multiAddCharExtRep, mul_one χ]

/-- Canonical `M`-intertwining subrepresentation inclusion
$\iota_{\chi, S} : \chi \to E_{\chi, (\psi_\tau)_{\tau \in S}}$, $x \mapsto (x, 0)$. -/
def multiAddCharExtInl (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (ofLinearCharacter χ).IntertwiningMap (multiAddCharExtRep χ S ψ) :=
  ⟨LinearMap.inl E E (⨁ _ : S, E), fun m ↦ LinearMap.ext fun x ↦ by
    ext <;> simp [ofLinearCharacter_apply]⟩

lemma multiAddCharExtInl_def (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (multiAddCharExtInl χ S ψ).toLinearMap = LinearMap.inl E E (⨁ _ : S, E) := by
  rw [multiAddCharExtInl]

@[simp, grind =] lemma multiAddCharExtInl_apply (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (x : E) :
    multiAddCharExtInl χ S ψ x = (x, 0) := by
  change (multiAddCharExtInl χ S ψ).toLinearMap x = _; rw [multiAddCharExtInl_def]; rfl

/-- Canonical `M`-intertwining quotient projection
$\pi_{\chi, S} : E_{\chi, (\psi_\tau)_{\tau \in S}} \to \bigoplus_{\tau \in S} \chi$,
$(x, y) \mapsto y$. -/
def multiAddCharExtPrj (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (multiAddCharExtRep χ S ψ).IntertwiningMap
      (Representation.directSum fun _ : S ↦ ofLinearCharacter χ) :=
  ⟨LinearMap.snd E E (⨁ _ : S, E), fun m ↦ LinearMap.ext fun p ↦ by
    apply DFinsupp.ext; intro τ
    simp [ofLinearCharacter_apply, DirectSum.smul_apply, smul_eq_mul]⟩

lemma multiAddCharExtPrj_def (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (multiAddCharExtPrj χ S ψ).toLinearMap = LinearMap.snd E E (⨁ _ : S, E) := by
  rw [multiAddCharExtPrj]

@[simp, grind =] lemma multiAddCharExtPrj_apply (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (p : E × (⨁ _ : S, E)) :
    multiAddCharExtPrj χ S ψ p = p.2 := by
  change (multiAddCharExtPrj χ S ψ).toLinearMap p = _; rw [multiAddCharExtPrj_def]; rfl

/-- Short exactness of $0 \to \chi \xrightarrow{\iota_{\chi, S}} E_{\chi, (\psi_\tau)_{\tau \in S}}
\xrightarrow{\pi_{\chi, S}} \bigoplus_{\tau \in S} \chi \to 0$. -/
theorem isShortExact_multiAddCharExt (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    IntertwiningMap.IsShortExact (multiAddCharExtInl χ S ψ) (multiAddCharExtPrj χ S ψ) := by
  rw [IntertwiningMap.isShortExact_iff, multiAddCharExtInl_def, multiAddCharExtPrj_def]
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨(0, y), multiAddCharExtPrj_apply χ S ψ (0, y)⟩,
    (LinearMap.range_inl E E (⨁ _ : S, E)).symm⟩
  rw [multiAddCharExtInl_apply, multiAddCharExtInl_apply] at h
  exact congrArg Prod.fst h

/-- Canonical `M`-representation equivalence
$\chi \otimes_E E_{1, (\psi_\tau)_{\tau \in S}} \simeq_{E[M]} E_{\chi, (\psi_\tau)_{\tau \in S}}$
sending $c \otimes (x, y) \mapsto (c x, c y)$. -/
noncomputable def multiAddCharExtTwistEquiv (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) :
    ((ofLinearCharacter χ).tprod (multiAddCharExtRep 1 S ψ)).Equiv (multiAddCharExtRep χ S ψ) :=
  .mk (tprodEquivCharTwist χ (multiAddCharExtRep 1 S ψ)).toLinearEquiv fun m ↦ by
    rw [← charTwist_multiAddCharExtRep_one χ S ψ]
    exact (tprodEquivCharTwist χ (multiAddCharExtRep 1 S ψ)).toIntertwiningMap.isIntertwining' m

lemma multiAddCharExtTwistEquiv_def (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (multiAddCharExtTwistEquiv χ S ψ).toLinearMap =
      (_root_.TensorProduct.lid E (E × (⨁ _ : S, E))).toLinearMap := by
  rw [multiAddCharExtTwistEquiv]
  exact toLinearMap_tprodEquivCharTwist χ (multiAddCharExtRep 1 S ψ)

@[simp, grind =] lemma multiAddCharExtTwistEquiv_tmul (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (c : E) (p : E × (⨁ _ : S, E)) :
    multiAddCharExtTwistEquiv χ S ψ (c ⊗ₜ[E] p) = c • p := by
  change (multiAddCharExtTwistEquiv χ S ψ).toLinearMap (c ⊗ₜ[E] p) = c • p
  rw [multiAddCharExtTwistEquiv_def, LinearEquiv.coe_coe, _root_.TensorProduct.lid_tmul]

@[simp, grind =] lemma multiAddCharExtTwistEquiv_symm_apply (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (p : E × (⨁ _ : S, E)) :
    (multiAddCharExtTwistEquiv χ S ψ).symm p = (1 : E) ⊗ₜ[E] p := by
  rw [multiAddCharExtTwistEquiv]
  exact tprodEquivCharTwist_symm_apply χ (multiAddCharExtRep 1 S ψ) p

/-- Canonical `M`-representation equivalence
$E_{\chi, (\psi_\tau)_{\tau \in \{\sigma\}}} \simeq_{E[M]} E_{\chi, \psi_\sigma}$ over any
singleton `{σ} : Finset ι`. -/
noncomputable def multiAddCharExtSingletonEquiv (χ : M →* Eˣ) (σ : ι)
    (ψ : ι → (Additive M →+ E)) :
    (multiAddCharExtRep χ {σ} ψ).Equiv (addCharExtRep χ (ψ σ)) :=
  .mk ((LinearEquiv.refl E E).prodCongr
      ((DirectSum.linearEquivFunOnFintype E ({σ} : Finset ι) fun _ ↦ E).trans
        (LinearEquiv.funUnique ({σ} : Finset ι) E E)))
    fun m ↦ LinearMap.ext fun p ↦ by
      have hdef : (default : ({σ} : Finset ι)) = ⟨σ, Finset.mem_singleton_self σ⟩ :=
        Subsingleton.elim _ _
      ext
      · change (χ m : E) * (p.1 + ∑ τ : ({σ} : Finset ι), ψ τ.1 (Additive.ofMul m) * p.2 τ) =
          (χ m : E) * (p.1 + ψ σ (Additive.ofMul m) * p.2 default)
        rw [Fintype.sum_unique, hdef]
      · change ((χ m : E) • p.2) default = (χ m : E) * p.2 default
        rw [DirectSum.smul_apply, smul_eq_mul]

@[simp, grind =] lemma multiAddCharExtSingletonEquiv_apply (χ : M →* Eˣ) (σ : ι)
    (ψ : ι → (Additive M →+ E)) (p : E × (⨁ _ : ({σ} : Finset ι), E)) :
    multiAddCharExtSingletonEquiv χ σ ψ p = (p.1, p.2 ⟨σ, Finset.mem_singleton_self σ⟩) := by
  rw [multiAddCharExtSingletonEquiv]
  change (p.1, p.2 default) = _
  rw [Subsingleton.elim (default : ({σ} : Finset ι)) ⟨σ, Finset.mem_singleton_self σ⟩]

@[simp, grind =] lemma multiAddCharExtSingletonEquiv_symm_apply (χ : M →* Eˣ) (σ : ι)
    (ψ : ι → (Additive M →+ E)) (q : E × E) :
    (multiAddCharExtSingletonEquiv χ σ ψ).symm q =
      (q.1, (DirectSum.linearEquivFunOnFintype E ({σ} : Finset ι) fun _ ↦ E).symm
        fun _ ↦ q.2) := by
  rw [multiAddCharExtSingletonEquiv]; rfl

end MultiAddCharExt

section MultiAddCharExtDir

variable {ι M E : Type*} [DecidableEq ι] [Monoid M] [CommRing E]

/-- Directional summand inclusion $\eta_{\chi, \tau} : E_{\chi, \psi_\tau} \to
E_{\chi, (\psi_\tau)_{\tau \in S}}$, $(x, y) \mapsto (x, e_\tau(y))$ for $\tau \in S$. -/
def multiAddCharExtDirInl (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) (τ : S) :
    (addCharExtRep χ (ψ τ.1)).IntertwiningMap (multiAddCharExtRep χ S ψ) where
  toLinearMap :=
    (LinearMap.fst E E E).prod ((DirectSum.lof E S (fun _ ↦ E) τ).comp (LinearMap.snd E E E))
  isIntertwining' m := LinearMap.ext fun p ↦ by
    refine Prod.ext ?_ ?_
    · change (χ m : E) * (p.1 + ψ τ.1 (Additive.ofMul m) * p.2) =
        (χ m : E) * (p.1 +
          ∑ τ' : S, ψ τ'.1 (Additive.ofMul m) * (DirectSum.lof E S (fun _ ↦ E) τ p.2) τ')
      have hsum : (∑ τ' : S,
            ψ τ'.1 (Additive.ofMul m) * (DirectSum.lof E S (fun _ ↦ E) τ p.2) τ') =
          ψ τ.1 (Additive.ofMul m) * p.2 := by
        rw [Finset.sum_eq_single τ]
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same]
        · intro τ' _ hne
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne τ τ' _ hne, mul_zero]
        · intro habs; exact (habs (Finset.mem_univ τ)).elim
      rw [hsum]
    · change DirectSum.lof E S (fun _ ↦ E) τ ((χ m : E) * p.2) =
        (χ m : E) • DirectSum.lof E S (fun _ ↦ E) τ p.2
      rw [← smul_eq_mul, map_smul]

lemma multiAddCharExtDirInl_def (χ : M →* Eˣ) (S : Finset ι) (ψ : ι → (Additive M →+ E)) (τ : S) :
    (multiAddCharExtDirInl χ S ψ τ).toLinearMap =
      (LinearMap.fst E E E).prod
        ((DirectSum.lof E S (fun _ ↦ E) τ).comp (LinearMap.snd E E E)) := by
  rw [multiAddCharExtDirInl]

@[simp, grind =] lemma multiAddCharExtDirInl_apply (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ : S) (p : E × E) :
    multiAddCharExtDirInl χ S ψ τ p = (p.1, DirectSum.lof E S (fun _ ↦ E) τ p.2) := by
  change (multiAddCharExtDirInl χ S ψ τ).toLinearMap p = _; rw [multiAddCharExtDirInl_def]; rfl

/-- Compatibility of $\eta_{\chi, \tau}$ with the base inclusions:
$\eta_{\chi, \tau} \circ \iota_{\chi, \psi_\tau} = \iota_{\chi, S}$. -/
@[simp, grind =] theorem multiAddCharExtDirInl_comp_inl (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ : S) :
    (multiAddCharExtDirInl χ S ψ τ).comp (addCharExtInl χ (ψ τ.1)) =
      multiAddCharExtInl χ S ψ := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro x
  change multiAddCharExtDirInl χ S ψ τ (addCharExtInl χ (ψ τ.1) x) = multiAddCharExtInl χ S ψ x
  simp

/-- Compatibility of $\eta_{\chi, \tau}$ with the quotient projections:
$\pi_{\chi, S}(\eta_{\chi, \tau}(w)) = e_\tau(\pi_{\chi, \psi_\tau}(w))$. -/
@[grind =] theorem multiAddCharExtPrj_dirInl (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ : S) (w : E × E) :
    multiAddCharExtPrj χ S ψ (multiAddCharExtDirInl χ S ψ τ w) =
      DirectSum.lof E S (fun _ ↦ E) τ (addCharExtPrj χ (ψ τ.1) w) := by
  simp

end MultiAddCharExtDir

/-! ### Algebraic parabolic coinduction and left exactness -/

section ParabolicCoinduction

variable {ι G M E : Type*} [Group G] [Monoid M] [CommRing E]
  (P : Subgroup G) (π : P →* M) (χ : M →* Eˣ)

/-- Parabolically coinduced `G`-intertwining inclusion
$\mathrm{Coind}_P^G(\chi \circ \pi) \to \mathrm{Coind}_P^G(E_{\chi, \psi} \circ \pi)$ along a
subgroup `P : Subgroup G` and homomorphism `π : P →* M`. -/
def coindAddCharExtInl (ψ : Additive M →+ E) :
    (Representation.coind P.subtype ((ofLinearCharacter χ).comp π)).IntertwiningMap
      (Representation.coind P.subtype ((addCharExtRep χ ψ).comp π)) :=
  Representation.coindMap P.subtype ((addCharExtInl χ ψ).res π)

lemma coindAddCharExtInl_def (ψ : Additive M →+ E) :
    coindAddCharExtInl P π χ ψ =
      Representation.coindMap P.subtype ((addCharExtInl χ ψ).res π) := by
  rw [coindAddCharExtInl]

@[simp, grind =] lemma coindAddCharExtInl_apply_coe (ψ : Additive M →+ E)
    (f : coindV P.subtype ((ofLinearCharacter χ).comp π)) (g : G) :
    (coindAddCharExtInl P π χ ψ f).1 g = (f.1 g, 0) := by
  rw [coindAddCharExtInl_def, coindMap_coe_apply_apply, IntertwiningMap.coe_res,
    addCharExtInl_apply]

/-- Parabolically coinduced `G`-intertwining projection
$\mathrm{Coind}_P^G(E_{\chi, \psi} \circ \pi) \to \mathrm{Coind}_P^G(\chi \circ \pi)$. -/
def coindAddCharExtPrj (ψ : Additive M →+ E) :
    (Representation.coind P.subtype ((addCharExtRep χ ψ).comp π)).IntertwiningMap
      (Representation.coind P.subtype ((ofLinearCharacter χ).comp π)) :=
  Representation.coindMap P.subtype ((addCharExtPrj χ ψ).res π)

lemma coindAddCharExtPrj_def (ψ : Additive M →+ E) :
    coindAddCharExtPrj P π χ ψ =
      Representation.coindMap P.subtype ((addCharExtPrj χ ψ).res π) := by
  rw [coindAddCharExtPrj]

@[simp, grind =] lemma coindAddCharExtPrj_apply_coe (ψ : Additive M →+ E)
    (F : coindV P.subtype ((addCharExtRep χ ψ).comp π)) (g : G) :
    (coindAddCharExtPrj P π χ ψ F).1 g = (F.1 g).2 := by
  rw [coindAddCharExtPrj_def, coindMap_coe_apply_apply, IntertwiningMap.coe_res,
    addCharExtPrj_apply]

@[simp, grind =] lemma coindAddCharExtPrj_comp_inl (ψ : Additive M →+ E) :
    (coindAddCharExtPrj P π χ ψ).comp (coindAddCharExtInl P π χ ψ) = 0 := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro f; apply Subtype.ext; funext g
  change (coindAddCharExtPrj P π χ ψ (coindAddCharExtInl P π χ ψ f)).1 g = 0
  simp

/-- Parabolically coinduced `G`-intertwining inclusion
$\mathrm{Coind}_P^G(\chi \circ \pi) \to
\mathrm{Coind}_P^G(E_{\chi, (\psi_\tau)_{\tau \in S}} \circ \pi)$. -/
def coindMultiAddCharExtInl (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (Representation.coind P.subtype ((ofLinearCharacter χ).comp π)).IntertwiningMap
      (Representation.coind P.subtype ((multiAddCharExtRep χ S ψ).comp π)) :=
  Representation.coindMap P.subtype ((multiAddCharExtInl χ S ψ).res π)

lemma coindMultiAddCharExtInl_def (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    coindMultiAddCharExtInl P π χ S ψ =
      Representation.coindMap P.subtype ((multiAddCharExtInl χ S ψ).res π) := by
  rw [coindMultiAddCharExtInl]

@[simp, grind =] lemma coindMultiAddCharExtInl_apply_coe (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (f : coindV P.subtype ((ofLinearCharacter χ).comp π)) (g : G) :
    (coindMultiAddCharExtInl P π χ S ψ f).1 g = (f.1 g, 0) := by
  rw [coindMultiAddCharExtInl_def, coindMap_coe_apply_apply, IntertwiningMap.coe_res,
    multiAddCharExtInl_apply]

private def multiAddCharExtCoordPrj (S : Finset ι) (ψ : ι → (Additive M →+ E)) (τ : S) :
    (multiAddCharExtRep χ S ψ).IntertwiningMap (ofLinearCharacter χ) :=
  ⟨(DirectSum.component E S (fun _ ↦ E) τ).comp (LinearMap.snd E E (⨁ _ : S, E)),
    fun m ↦ LinearMap.ext fun p ↦ by simp [ofLinearCharacter_apply]⟩

private lemma multiAddCharExtCoordPrj_apply (S : Finset ι) (ψ : ι → (Additive M →+ E))
    (τ : S) (p : E × (⨁ _ : S, E)) :
    multiAddCharExtCoordPrj χ S ψ τ p = p.2 τ := rfl

/-- Parabolically coinduced `G`-intertwining projection
$\mathrm{Coind}_P^G(E_{\chi, (\psi_\tau)_{\tau \in S}} \circ \pi) \to
\bigoplus_{\tau \in S} \mathrm{Coind}_P^G(\chi \circ \pi)$ obtained via finiteness of `S`. -/
def coindMultiAddCharExtPrj (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    (Representation.coind P.subtype ((multiAddCharExtRep χ S ψ).comp π)).IntertwiningMap
      (Representation.directSum fun _ : S ↦
        Representation.coind P.subtype ((ofLinearCharacter χ).comp π)) where
  toLinearMap :=
    (DirectSum.linearEquivFunOnFintype E S
      (fun _ ↦ coindV P.subtype ((ofLinearCharacter χ).comp π))).symm.toLinearMap.comp
      (LinearMap.pi fun τ : S ↦
        (Representation.coindMap P.subtype
          ((multiAddCharExtCoordPrj χ S ψ τ).res π)).toLinearMap)
  isIntertwining' g₀ := LinearMap.ext fun F ↦ by
    let e := DirectSum.linearEquivFunOnFintype E S
      fun _ ↦ coindV P.subtype ((ofLinearCharacter χ).comp π)
    have he : ∀ (u : S → coindV P.subtype ((ofLinearCharacter χ).comp π)) (τ : S),
        e.symm u τ = u τ := fun u τ ↦
      (DirectSum.linearEquivFunOnFintype_apply E S _ (e.symm u) τ).symm.trans
        (congrFun (e.apply_symm_apply u) τ)
    apply DFinsupp.ext; intro τ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.directSum_apply,
      DirectSum.lmap_apply]
    rw [he, he]
    exact LinearMap.congr_fun
      ((Representation.coindMap P.subtype
        ((multiAddCharExtCoordPrj χ S ψ τ).res π)).isIntertwining' g₀) F

@[simp, grind =] lemma coindMultiAddCharExtPrj_apply_coe (S : Finset ι)
    (ψ : ι → (Additive M →+ E))
    (F : coindV P.subtype ((multiAddCharExtRep χ S ψ).comp π)) (τ : S) (g : G) :
    ((coindMultiAddCharExtPrj P π χ S ψ F) τ).1 g = (F.1 g).2 τ := by
  let e := DirectSum.linearEquivFunOnFintype E S
    fun _ ↦ coindV P.subtype ((ofLinearCharacter χ).comp π)
  have he : ∀ u, e.symm u τ = u τ := fun u ↦
    (DirectSum.linearEquivFunOnFintype_apply E S _ (e.symm u) τ).symm.trans
      (congrFun (e.apply_symm_apply u) τ)
  rw [coindMultiAddCharExtPrj]
  change (e.symm (fun τ' ↦
    Representation.coindMap P.subtype ((multiAddCharExtCoordPrj χ S ψ τ').res π) F) τ).1 g = _
  rw [he, coindMap_coe_apply_apply, IntertwiningMap.coe_res, multiAddCharExtCoordPrj_apply]

@[simp, grind =] lemma coindMultiAddCharExtPrj_comp_inl (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) :
    (coindMultiAddCharExtPrj P π χ S ψ).comp (coindMultiAddCharExtInl P π χ S ψ) = 0 := by
  apply IntertwiningMap.ext; apply LinearMap.ext; intro f
  apply DFinsupp.ext; intro τ; apply Subtype.ext; funext g
  change ((coindMultiAddCharExtPrj P π χ S ψ (coindMultiAddCharExtInl P π χ S ψ f)) τ).1 g = 0
  simp

/-- Injectivity of the parabolically coinduced rank-two inclusion
$\mathrm{Coind}_P^G(\chi \circ \pi) \to \mathrm{Coind}_P^G(E_{\chi, \psi} \circ \pi)$. -/
theorem coindAddCharExtInl_injective (ψ : Additive M →+ E) :
    Function.Injective (coindAddCharExtInl P π χ ψ) := by
  intro f₁ f₂ h; apply Subtype.ext; funext g
  have hg := congrFun (congrArg Subtype.val h) g
  rw [coindAddCharExtInl_apply_coe, coindAddCharExtInl_apply_coe] at hg
  exact congrArg Prod.fst hg

/-- Exactness at the middle term of the parabolically coinduced rank-two sequence:
$\ker(\mathrm{Coind}_P^G(\pi_{\chi, \psi})) = \mathrm{im}(\mathrm{Coind}_P^G(\iota_{\chi, \psi}))$.
-/
theorem ker_coindAddCharExtPrj_eq_range (ψ : Additive M →+ E) :
    LinearMap.ker (coindAddCharExtPrj P π χ ψ).toLinearMap =
      LinearMap.range (coindAddCharExtInl P π χ ψ).toLinearMap := by
  ext F; rw [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have h2 : ∀ g : G, (F.1 g).2 = 0 := fun g ↦ by
      have hg : (coindAddCharExtPrj P π χ ψ F).1 g = 0 := congrFun (congrArg Subtype.val hF) g
      rwa [coindAddCharExtPrj_apply_coe] at hg
    refine ⟨⟨fun g ↦ (F.1 g).1, fun p g ↦ ?_⟩, ?_⟩
    · have hp := congrArg Prod.fst (F.2 p g)
      simp only [MonoidHom.comp_apply, addCharExtRep_apply, h2 g, mul_zero, add_zero,
        ofLinearCharacter_apply] at hp ⊢
      exact hp
    · apply Subtype.ext; funext g
      change (coindAddCharExtInl P π χ ψ ⟨fun g ↦ (F.1 g).1, _⟩).1 g = F.1 g
      rw [coindAddCharExtInl_apply_coe]
      exact Prod.ext rfl (h2 g).symm
  · rintro ⟨f, rfl⟩
    apply Subtype.ext; funext g
    change (coindAddCharExtPrj P π χ ψ (coindAddCharExtInl P π χ ψ f)).1 g = 0
    simp

/-- Injectivity of the parabolically coinduced multi-directional inclusion
$\mathrm{Coind}_P^G(\chi \circ \pi) \to
\mathrm{Coind}_P^G(E_{\chi, (\psi_\tau)_{\tau \in S}} \circ \pi)$. -/
theorem coindMultiAddCharExtInl_injective (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    Function.Injective (coindMultiAddCharExtInl P π χ S ψ) := by
  intro f₁ f₂ h; apply Subtype.ext; funext g
  have hg := congrFun (congrArg Subtype.val h) g
  rw [coindMultiAddCharExtInl_apply_coe, coindMultiAddCharExtInl_apply_coe] at hg
  exact congrArg Prod.fst hg

/-- Exactness at the middle term of the parabolically coinduced multi-directional sequence:
the kernel of `coindMultiAddCharExtPrj` equals the range of `coindMultiAddCharExtInl`. -/
theorem ker_coindMultiAddCharExtPrj_eq_range (S : Finset ι) (ψ : ι → (Additive M →+ E)) :
    LinearMap.ker (coindMultiAddCharExtPrj P π χ S ψ).toLinearMap =
      LinearMap.range (coindMultiAddCharExtInl P π χ S ψ).toLinearMap := by
  ext F; rw [LinearMap.mem_ker, LinearMap.mem_range]
  refine ⟨fun hF ↦ ?_, ?_⟩
  · have h2 : ∀ g : G, (F.1 g).2 = 0 := fun g ↦ by
      apply DFinsupp.ext; intro τ
      have hτ : ((coindMultiAddCharExtPrj P π χ S ψ F) τ).1 g = 0 := by
        have hFτ : (coindMultiAddCharExtPrj P π χ S ψ F) τ = 0 :=
          (DFunLike.congr_fun hF τ).trans (DFinsupp.zero_apply (i := τ))
        exact congrFun (congrArg Subtype.val hFτ) g
      rwa [coindMultiAddCharExtPrj_apply_coe] at hτ
    refine ⟨⟨fun g ↦ (F.1 g).1, fun p g ↦ ?_⟩, ?_⟩
    · have hp := congrArg Prod.fst (F.2 p g)
      simp only [MonoidHom.comp_apply, multiAddCharExtRep_apply, h2 g, DirectSum.zero_apply,
        mul_zero, Finset.sum_const_zero, add_zero, ofLinearCharacter_apply] at hp ⊢
      exact hp
    · apply Subtype.ext; funext g
      change (coindMultiAddCharExtInl P π χ S ψ ⟨fun g ↦ (F.1 g).1, _⟩).1 g = F.1 g
      rw [coindMultiAddCharExtInl_apply_coe]
      exact Prod.ext rfl (h2 g).symm
  · rintro ⟨f, rfl⟩
    apply DFinsupp.ext; intro τ; apply Subtype.ext; funext g
    change ((coindMultiAddCharExtPrj P π χ S ψ (coindMultiAddCharExtInl P π χ S ψ f)) τ).1 g = 0
    simp

end ParabolicCoinduction

/-! ### Unipotent and $\chi$-twisted $\mathcal{L}$-invariant torus representations -/

section LInvTorusRep

variable {ι R E : Type*} [CommRing R] [CommRing E]

/-- Torus root-ratio homomorphism $T(R) = R^\times \times R^\times \to R^\times$,
$(a, d) \mapsto a d^{-1}$. -/
def torusRootRatioHom : Rˣ × Rˣ →* Rˣ where
  toFun t := t.1 * t.2⁻¹
  map_one' := by simp
  map_mul' s t := by
    change (s.1 * t.1) * (s.2 * t.2)⁻¹ = (s.1 * s.2⁻¹) * (t.1 * t.2⁻¹)
    rw [mul_inv, mul_mul_mul_comm]

@[simp, grind =] lemma torusRootRatioHom_apply (t : Rˣ × Rˣ) :
    torusRootRatioHom t = t.1 * t.2⁻¹ := by rw [torusRootRatioHom]; rfl

variable (ψ_p : ι → (Additive Rˣ →+ E)) (ψ_ur : Additive Rˣ →+ E)

/-- Directional torus-pullback additive character
$(a, d) \mapsto \log_{\tau, -\mathcal{L}_\tau}(a d^{-1})$ on `Rˣ × Rˣ`. -/
def torusBranchedLogAddChar (L : ι → E) (τ : ι) : Additive (Rˣ × Rˣ) →+ E :=
  (branchedLogAddChar ψ_p ψ_ur τ (-L τ)).comp (MonoidHom.toAdditive torusRootRatioHom)

lemma torusBranchedLogAddChar_def (L : ι → E) (τ : ι) :
    torusBranchedLogAddChar ψ_p ψ_ur L τ =
      (branchedLogAddChar ψ_p ψ_ur τ (-L τ)).comp (MonoidHom.toAdditive torusRootRatioHom) := by
  rw [torusBranchedLogAddChar]

@[simp, grind =] lemma torusBranchedLogAddChar_apply (L : ι → E) (τ : ι)
    (x : Additive (Rˣ × Rˣ)) :
    torusBranchedLogAddChar ψ_p ψ_ur L τ x =
      ψ_p τ (Additive.ofMul ((Additive.toMul x).1 * (Additive.toMul x).2⁻¹)) -
        L τ * ψ_ur (Additive.ofMul ((Additive.toMul x).1 * (Additive.toMul x).2⁻¹)) := by
  rw [torusBranchedLogAddChar_def, AddMonoidHom.comp_apply]
  change branchedLogAddChar ψ_p ψ_ur τ (-L τ)
      (Additive.ofMul (torusRootRatioHom (Additive.toMul x))) = _
  rw [torusRootRatioHom_apply, branchedLogAddChar_apply, neg_mul, sub_eq_add_neg]

/-- Unipotent $\mathcal{L}$-invariant torus representation
$\psi(\underline{\mathcal{L}}_S) = E_{1, (\tau \mapsto \log_{\tau, -\mathcal{L}_\tau}(a d^{-1}))}$
of `Rˣ × Rˣ` on $E \times \bigoplus_{\tau \in S} E$. -/
def unipotentLInvTorusRep (S : Finset ι) (L : ι → E) :
    Representation E (Rˣ × Rˣ) (E × (⨁ _ : S, E)) :=
  multiAddCharExtRep 1 S (torusBranchedLogAddChar ψ_p ψ_ur L)

lemma unipotentLInvTorusRep_def (S : Finset ι) (L : ι → E) :
    unipotentLInvTorusRep ψ_p ψ_ur S L =
      multiAddCharExtRep 1 S (torusBranchedLogAddChar ψ_p ψ_ur L) := by
  rw [unipotentLInvTorusRep]

@[simp, grind =] lemma unipotentLInvTorusRep_apply (S : Finset ι) (L : ι → E) (t : Rˣ × Rˣ)
    (p : E × (⨁ _ : S, E)) :
    unipotentLInvTorusRep ψ_p ψ_ur S L t p =
      (p.1 + ∑ τ : S, torusBranchedLogAddChar ψ_p ψ_ur L τ.1 (Additive.ofMul t) * p.2 τ, p.2) := by
  rw [unipotentLInvTorusRep_def, multiAddCharExtRep_apply, MonoidHom.one_apply, Units.val_one,
    one_mul, one_smul]

/-- Twisted $\mathcal{L}$-invariant torus representation
$\chi \otimes_E \psi(\underline{\mathcal{L}}_S) =
E_{\chi, (\tau \mapsto \log_{\tau, -\mathcal{L}_\tau}(a d^{-1}))_{\tau \in S}}$ of `Rˣ × Rˣ`. -/
def twistedLInvTorusRep (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) :
    Representation E (Rˣ × Rˣ) (E × (⨁ _ : S, E)) :=
  multiAddCharExtRep χ S (torusBranchedLogAddChar ψ_p ψ_ur L)

lemma twistedLInvTorusRep_def (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) :
    twistedLInvTorusRep ψ_p ψ_ur χ S L =
      multiAddCharExtRep χ S (torusBranchedLogAddChar ψ_p ψ_ur L) := by
  rw [twistedLInvTorusRep]

@[simp, grind =] lemma twistedLInvTorusRep_apply (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E)
    (t : Rˣ × Rˣ) (p : E × (⨁ _ : S, E)) :
    twistedLInvTorusRep ψ_p ψ_ur χ S L t p =
      ((χ t : E) *
        (p.1 + ∑ τ : S, torusBranchedLogAddChar ψ_p ψ_ur L τ.1 (Additive.ofMul t) * p.2 τ),
        (χ t : E) • p.2) := by
  rw [twistedLInvTorusRep_def, multiAddCharExtRep_apply]

/-- Rank-two single-embedding unipotent $\mathcal{L}$-invariant torus representation
$\psi(\mathcal{L}_\sigma) = E_{1, ((a, d) \mapsto \log_{\sigma, -\mathcal{L}_\sigma}(a d^{-1}))}$
of `Rˣ × Rˣ` on `E × E`. -/
def singleLInvTorusRep (σ : ι) (L : E) : Representation E (Rˣ × Rˣ) (E × E) :=
  addCharExtRep 1 ((branchedLogAddChar ψ_p ψ_ur σ (-L)).comp
    (MonoidHom.toAdditive torusRootRatioHom))

lemma singleLInvTorusRep_def (σ : ι) (L : E) :
    singleLInvTorusRep ψ_p ψ_ur σ L =
      addCharExtRep 1 ((branchedLogAddChar ψ_p ψ_ur σ (-L)).comp
        (MonoidHom.toAdditive torusRootRatioHom)) := by
  rw [singleLInvTorusRep]

@[simp, grind =] lemma singleLInvTorusRep_apply (σ : ι) (L : E) (t : Rˣ × Rˣ) (p : E × E) :
    singleLInvTorusRep ψ_p ψ_ur σ L t p =
      (p.1 + (ψ_p σ (Additive.ofMul (t.1 * t.2⁻¹)) -
        L * ψ_ur (Additive.ofMul (t.1 * t.2⁻¹))) * p.2, p.2) := by
  rw [singleLInvTorusRep_def, addCharExtRep_apply, MonoidHom.one_apply, Units.val_one, one_mul,
    one_mul, AddMonoidHom.comp_apply]
  change (p.1 + branchedLogAddChar ψ_p ψ_ur σ (-L)
      (Additive.ofMul (torusRootRatioHom t)) * p.2, p.2) = _
  rw [torusRootRatioHom_apply, branchedLogAddChar_apply, neg_mul, sub_eq_add_neg]

lemma singleLInvTorusRep_eq_addCharExtRep (σ : ι) (L : ι → E) :
    singleLInvTorusRep ψ_p ψ_ur σ (L σ) =
      addCharExtRep 1 (torusBranchedLogAddChar ψ_p ψ_ur L σ) := by
  rw [singleLInvTorusRep_def, torusBranchedLogAddChar_def]

/-- Canonical `Rˣ × Rˣ`-representation equivalence identifying the literal tensor product
`(ofLinearCharacter χ).tprod (unipotentLInvTorusRep ψ_p ψ_ur S L)` with
`twistedLInvTorusRep ψ_p ψ_ur χ S L`. -/
noncomputable def twistedLInvTorusRepEquiv (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) :
    ((ofLinearCharacter χ).tprod (unipotentLInvTorusRep ψ_p ψ_ur S L)).Equiv
      (twistedLInvTorusRep ψ_p ψ_ur χ S L) :=
  .mk (multiAddCharExtTwistEquiv χ S (torusBranchedLogAddChar ψ_p ψ_ur L)).toLinearEquiv fun t ↦ by
    rw [unipotentLInvTorusRep_def, twistedLInvTorusRep_def]
    exact (multiAddCharExtTwistEquiv χ S
      (torusBranchedLogAddChar ψ_p ψ_ur L)).toIntertwiningMap.isIntertwining' t

lemma twistedLInvTorusRepEquiv_def (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) :
    (twistedLInvTorusRepEquiv ψ_p ψ_ur χ S L).toLinearEquiv =
      (multiAddCharExtTwistEquiv χ S (torusBranchedLogAddChar ψ_p ψ_ur L)).toLinearEquiv := by
  rw [twistedLInvTorusRepEquiv]; rfl

@[simp, grind =] lemma twistedLInvTorusRepEquiv_tmul (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι)
    (L : ι → E) (c : E) (p : E × (⨁ _ : S, E)) :
    twistedLInvTorusRepEquiv ψ_p ψ_ur χ S L (c ⊗ₜ[E] p) = c • p := by
  change (twistedLInvTorusRepEquiv ψ_p ψ_ur χ S L).toLinearEquiv (c ⊗ₜ[E] p) = c • p
  rw [twistedLInvTorusRepEquiv_def]
  exact multiAddCharExtTwistEquiv_tmul χ S (torusBranchedLogAddChar ψ_p ψ_ur L) c p

@[simp, grind =] lemma twistedLInvTorusRepEquiv_symm_apply (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι)
    (L : ι → E) (p : E × (⨁ _ : S, E)) :
    (twistedLInvTorusRepEquiv ψ_p ψ_ur χ S L).symm p = (1 : E) ⊗ₜ[E] p := by
  change (twistedLInvTorusRepEquiv ψ_p ψ_ur χ S L).toLinearEquiv.symm p = _
  rw [twistedLInvTorusRepEquiv_def]
  exact multiAddCharExtTwistEquiv_symm_apply χ S (torusBranchedLogAddChar ψ_p ψ_ur L) p

/-- Canonical `Rˣ × Rˣ`-representation equivalence identifying
$\psi(\underline{\mathcal{L}}_{\{\sigma\}})$ with $\psi(\mathcal{L}_\sigma)$. -/
noncomputable def unipotentLInvTorusSingletonEquiv (σ : ι) (L : ι → E) :
    (unipotentLInvTorusRep ψ_p ψ_ur {σ} L).Equiv (singleLInvTorusRep ψ_p ψ_ur σ (L σ)) :=
  .mk (multiAddCharExtSingletonEquiv 1 σ (torusBranchedLogAddChar ψ_p ψ_ur L)).toLinearEquiv
    fun t ↦ by
      rw [unipotentLInvTorusRep_def, singleLInvTorusRep_eq_addCharExtRep]
      exact (multiAddCharExtSingletonEquiv 1 σ
        (torusBranchedLogAddChar ψ_p ψ_ur L)).toIntertwiningMap.isIntertwining' t

lemma unipotentLInvTorusSingletonEquiv_def (σ : ι) (L : ι → E) :
    (unipotentLInvTorusSingletonEquiv ψ_p ψ_ur σ L).toLinearEquiv =
      (multiAddCharExtSingletonEquiv 1 σ (torusBranchedLogAddChar ψ_p ψ_ur L)).toLinearEquiv := by
  rw [unipotentLInvTorusSingletonEquiv]; rfl

@[simp, grind =] lemma unipotentLInvTorusSingletonEquiv_apply (σ : ι) (L : ι → E)
    (p : E × (⨁ _ : ({σ} : Finset ι), E)) :
    unipotentLInvTorusSingletonEquiv ψ_p ψ_ur σ L p =
      (p.1, p.2 ⟨σ, Finset.mem_singleton_self σ⟩) := by
  change (unipotentLInvTorusSingletonEquiv ψ_p ψ_ur σ L).toLinearEquiv p = _
  rw [unipotentLInvTorusSingletonEquiv_def]
  exact multiAddCharExtSingletonEquiv_apply 1 σ (torusBranchedLogAddChar ψ_p ψ_ur L) p

@[simp, grind =] lemma unipotentLInvTorusSingletonEquiv_symm_apply (σ : ι) (L : ι → E)
    (q : E × E) :
    (unipotentLInvTorusSingletonEquiv ψ_p ψ_ur σ L).symm q =
      (q.1, (DirectSum.linearEquivFunOnFintype E ({σ} : Finset ι) fun _ ↦ E).symm
        fun _ ↦ q.2) := by
  change (unipotentLInvTorusSingletonEquiv ψ_p ψ_ur σ L).toLinearEquiv.symm q = _
  rw [unipotentLInvTorusSingletonEquiv_def]
  exact multiAddCharExtSingletonEquiv_symm_apply 1 σ (torusBranchedLogAddChar ψ_p ψ_ur L) q

end LInvTorusRep

/-! ### Amalgamated pushout isomorphisms and two-directional non-split witnesses -/

section AmalgamatedPushout

variable {ι M R E : Type*} [DecidableEq ι] [Monoid M] [CommRing R] [CommRing E]

/-- Canonical `M`-representation amalgamated pushout isomorphism
$\bigoplus_{\tau \in S, \chi} E_{\chi, \psi_\tau} \simeq_{E[M]} E_{\chi, (\psi_\tau)_{\tau \in S}}$
for any nonempty finite subset `S : Finset ι` witnessed by `τ₀ : S`. -/
noncomputable def multiAddCharExtAmalgamatedEquiv (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ₀ : S) :
    (indexedAmalgamatedSum fun τ : S ↦ addCharExtInl χ (ψ τ.1)).Equiv
      (multiAddCharExtRep χ S ψ) :=
  indexedAmalgamatedExtensionEquiv τ₀
    (fun τ : S ↦ addCharExtInl χ (ψ τ.1)) (fun τ : S ↦ addCharExtPrj χ (ψ τ.1))
    (multiAddCharExtInl χ S ψ) (multiAddCharExtDirInl χ S ψ) (multiAddCharExtPrj χ S ψ)
    (fun τ : S ↦ isShortExact_addCharExt χ (ψ τ.1)) (isShortExact_multiAddCharExt χ S ψ)
    (multiAddCharExtDirInl_comp_inl χ S ψ) (multiAddCharExtPrj_dirInl χ S ψ)

lemma multiAddCharExtAmalgamatedEquiv_def (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ₀ : S) :
    multiAddCharExtAmalgamatedEquiv χ S ψ τ₀ =
      indexedAmalgamatedExtensionEquiv τ₀
        (fun τ : S ↦ addCharExtInl χ (ψ τ.1)) (fun τ : S ↦ addCharExtPrj χ (ψ τ.1))
        (multiAddCharExtInl χ S ψ) (multiAddCharExtDirInl χ S ψ) (multiAddCharExtPrj χ S ψ)
        (fun τ : S ↦ isShortExact_addCharExt χ (ψ τ.1)) (isShortExact_multiAddCharExt χ S ψ)
        (multiAddCharExtDirInl_comp_inl χ S ψ) (multiAddCharExtPrj_dirInl χ S ψ) := by
  rw [multiAddCharExtAmalgamatedEquiv]

@[simp, grind =] lemma multiAddCharExtAmalgamatedEquiv_mk (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ₀ : S) (x : ⨁ _ : S, E × E) :
    multiAddCharExtAmalgamatedEquiv χ S ψ τ₀ (Submodule.Quotient.mk x) =
      DirectSum.toModule E S (E × (⨁ _ : S, E))
        (fun τ ↦ (multiAddCharExtDirInl χ S ψ τ).toLinearMap) x := by
  rw [multiAddCharExtAmalgamatedEquiv_def, indexedAmalgamatedExtensionEquiv_mk]

@[grind =] lemma multiAddCharExtAmalgamatedEquiv_inl (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ₀ τ : S) (w : E × E) :
    multiAddCharExtAmalgamatedEquiv χ S ψ τ₀
      (indexedAmalgamatedInl (fun τ' : S ↦ addCharExtInl χ (ψ τ'.1)) τ w) =
      multiAddCharExtDirInl χ S ψ τ w := by
  rw [multiAddCharExtAmalgamatedEquiv_def, indexedAmalgamatedExtensionEquiv_inl]

@[grind =] lemma multiAddCharExtAmalgamatedEquiv_symm_dirInl (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ₀ τ : S) (w : E × E) :
    (multiAddCharExtAmalgamatedEquiv χ S ψ τ₀).symm (multiAddCharExtDirInl χ S ψ τ w) =
      indexedAmalgamatedInl (fun τ' : S ↦ addCharExtInl χ (ψ τ'.1)) τ w := by
  rw [multiAddCharExtAmalgamatedEquiv_def, indexedAmalgamatedExtensionEquiv_symm_apply_η]

@[simp, grind =] lemma multiAddCharExtAmalgamatedEquiv_symm_lof (χ : M →* Eˣ) (S : Finset ι)
    (ψ : ι → (Additive M →+ E)) (τ₀ τ : S) (x y : E) :
    (multiAddCharExtAmalgamatedEquiv χ S ψ τ₀).symm (x, DirectSum.lof E S (fun _ ↦ E) τ y) =
      indexedAmalgamatedInl (fun τ' : S ↦ addCharExtInl χ (ψ τ'.1)) τ (x, y) := by
  simpa only [multiAddCharExtDirInl_apply] using
    multiAddCharExtAmalgamatedEquiv_symm_dirInl χ S ψ τ₀ τ (x, y)

/-- Canonical `Rˣ × Rˣ`-representation amalgamated pushout isomorphism
$\bigoplus_{\tau \in S, \chi} E_{\chi, ((a, d) \mapsto \log_{\tau, -\mathcal{L}_\tau}(a d^{-1}))}
\simeq_{E[R^\times \times R^\times]} \chi \otimes_E \psi(\underline{\mathcal{L}}_S)$ for `τ₀ : S`.
-/
noncomputable def twistedLInvTorusAmalgamatedEquiv (ψ_p : ι → (Additive Rˣ →+ E))
    (ψ_ur : Additive Rˣ →+ E) (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) (τ₀ : S) :
    (indexedAmalgamatedSum fun τ : S ↦
      addCharExtInl χ (torusBranchedLogAddChar ψ_p ψ_ur L τ.1)).Equiv
      (twistedLInvTorusRep ψ_p ψ_ur χ S L) :=
  .mk (multiAddCharExtAmalgamatedEquiv χ S
      (torusBranchedLogAddChar ψ_p ψ_ur L) τ₀).toLinearEquiv fun t ↦ by
    rw [twistedLInvTorusRep_def]
    exact (multiAddCharExtAmalgamatedEquiv χ S
      (torusBranchedLogAddChar ψ_p ψ_ur L) τ₀).toIntertwiningMap.isIntertwining' t

lemma twistedLInvTorusAmalgamatedEquiv_def (ψ_p : ι → (Additive Rˣ →+ E))
    (ψ_ur : Additive Rˣ →+ E) (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) (τ₀ : S) :
    (twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀).toLinearEquiv =
      (multiAddCharExtAmalgamatedEquiv χ S
        (torusBranchedLogAddChar ψ_p ψ_ur L) τ₀).toLinearEquiv := by
  rw [twistedLInvTorusAmalgamatedEquiv]; rfl

@[simp, grind =] lemma twistedLInvTorusAmalgamatedEquiv_mk (ψ_p : ι → (Additive Rˣ →+ E))
    (ψ_ur : Additive Rˣ →+ E) (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) (τ₀ : S)
    (x : ⨁ _ : S, E × E) :
    twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀ (Submodule.Quotient.mk x) =
      DirectSum.toModule E S (E × (⨁ _ : S, E))
        (fun τ ↦ (multiAddCharExtDirInl χ S
          (torusBranchedLogAddChar ψ_p ψ_ur L) τ).toLinearMap) x := by
  change (twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀).toLinearEquiv
      (Submodule.Quotient.mk x) = _
  rw [twistedLInvTorusAmalgamatedEquiv_def]
  exact multiAddCharExtAmalgamatedEquiv_mk χ S (torusBranchedLogAddChar ψ_p ψ_ur L) τ₀ x

@[grind =] lemma twistedLInvTorusAmalgamatedEquiv_inl (ψ_p : ι → (Additive Rˣ →+ E))
    (ψ_ur : Additive Rˣ →+ E) (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) (τ₀ τ : S)
    (w : E × E) :
    twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀
      (indexedAmalgamatedInl
        (fun τ' : S ↦ addCharExtInl χ (torusBranchedLogAddChar ψ_p ψ_ur L τ'.1)) τ w) =
      multiAddCharExtDirInl χ S (torusBranchedLogAddChar ψ_p ψ_ur L) τ w := by
  change (twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀).toLinearEquiv _ = _
  rw [twistedLInvTorusAmalgamatedEquiv_def]
  exact multiAddCharExtAmalgamatedEquiv_inl χ S (torusBranchedLogAddChar ψ_p ψ_ur L) τ₀ τ w

@[grind =] lemma twistedLInvTorusAmalgamatedEquiv_symm_dirInl (ψ_p : ι → (Additive Rˣ →+ E))
    (ψ_ur : Additive Rˣ →+ E) (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) (τ₀ τ : S)
    (w : E × E) :
    (twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀).symm
      (multiAddCharExtDirInl χ S (torusBranchedLogAddChar ψ_p ψ_ur L) τ w) =
      indexedAmalgamatedInl
        (fun τ' : S ↦ addCharExtInl χ (torusBranchedLogAddChar ψ_p ψ_ur L τ'.1)) τ w := by
  change (twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀).toLinearEquiv.symm _ = _
  rw [twistedLInvTorusAmalgamatedEquiv_def]
  exact multiAddCharExtAmalgamatedEquiv_symm_dirInl χ S (torusBranchedLogAddChar ψ_p ψ_ur L) τ₀ τ w

@[simp, grind =] lemma twistedLInvTorusAmalgamatedEquiv_symm_lof (ψ_p : ι → (Additive Rˣ →+ E))
    (ψ_ur : Additive Rˣ →+ E) (χ : Rˣ × Rˣ →* Eˣ) (S : Finset ι) (L : ι → E) (τ₀ τ : S)
    (x y : E) :
    (twistedLInvTorusAmalgamatedEquiv ψ_p ψ_ur χ S L τ₀).symm
      (x, DirectSum.lof E S (fun _ ↦ E) τ y) =
      indexedAmalgamatedInl
        (fun τ' : S ↦ addCharExtInl χ (torusBranchedLogAddChar ψ_p ψ_ur L τ'.1)) τ (x, y) := by
  simpa only [multiAddCharExtDirInl_apply] using
    twistedLInvTorusAmalgamatedEquiv_symm_dirInl ψ_p ψ_ur χ S L τ₀ τ (x, y)

end AmalgamatedPushout

section NonVacuityWitnesses

variable (E : Type*) [CommRing E]

/-- Coordinate additive characters on `Multiplicative (ℤ × ℤ)` indexed by `Bool`:
`false` extracts the first `ℤ`-coordinate and `true` extracts the second `ℤ`-coordinate in `E`. -/
def boolZProdAddChar : Bool → (Additive (Multiplicative (ℤ × ℤ)) →+ E)
  | false =>
    { toFun x := ((Multiplicative.toAdd (Additive.toMul x)).1 : E)
      map_zero' := by simp
      map_add' x y := by
        change ((Multiplicative.toAdd (Additive.toMul x * Additive.toMul y)).1 : E) = _
        rw [toAdd_mul, Prod.fst_add, Int.cast_add] }
  | true =>
    { toFun x := ((Multiplicative.toAdd (Additive.toMul x)).2 : E)
      map_zero' := by simp
      map_add' x y := by
        change ((Multiplicative.toAdd (Additive.toMul x * Additive.toMul y)).2 : E) = _
        rw [toAdd_mul, Prod.snd_add, Int.cast_add] }

lemma boolZProdAddChar_def (b : Bool) (x : Additive (Multiplicative (ℤ × ℤ))) :
    boolZProdAddChar E b x =
      if b then ((Multiplicative.toAdd (Additive.toMul x)).2 : E)
      else ((Multiplicative.toAdd (Additive.toMul x)).1 : E) := by
  cases b <;> rw [boolZProdAddChar] <;> rfl

@[simp, grind =] lemma boolZProdAddChar_false (x : Additive (Multiplicative (ℤ × ℤ))) :
    boolZProdAddChar E false x = ((Multiplicative.toAdd (Additive.toMul x)).1 : E) := by
  rw [boolZProdAddChar_def]; rfl

@[simp, grind =] lemma boolZProdAddChar_true (x : Additive (Multiplicative (ℤ × ℤ))) :
    boolZProdAddChar E true x = ((Multiplicative.toAdd (Additive.toMul x)).2 : E) := by
  rw [boolZProdAddChar_def]; rfl

/-- Over any nontrivial commutative ring `E`, neither directional coordinate extension
$E_{1, \psi_\tau}$ ($\tau \in \mathrm{Bool}$) of `Multiplicative (ℤ × ℤ)` splits. -/
theorem not_exists_retraction_boolZProdAddChar [Nontrivial E]
    (τ : (Finset.univ : Finset Bool)) :
    ¬ ∃ r : (addCharExtRep 1 (boolZProdAddChar E τ.1)).IntertwiningMap (ofLinearCharacter 1),
      r.comp (addCharExtInl 1 (boolZProdAddChar E τ.1)) = IntertwiningMap.id _ := by
  rw [exists_retraction_addCharExtInl_iff]
  intro h0; rcases τ with ⟨b, _⟩; cases b
  · have h1 := DFunLike.congr_fun h0 (Additive.ofMul (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))))
    rw [boolZProdAddChar_false, toMul_ofMul, toAdd_ofAdd] at h1
    simp at h1
  · have h1 := DFunLike.congr_fun h0 (Additive.ofMul (Multiplicative.ofAdd ((0 : ℤ), (1 : ℤ))))
    rw [boolZProdAddChar_true, toMul_ofMul, toAdd_ofAdd] at h1
    simp at h1

/-- Over any nontrivial commutative ring `E`, the two-directional combined extension
`multiAddCharExtRep 1 Finset.univ (boolZProdAddChar E)` acts nontrivially. -/
theorem multiAddCharExtRep_boolZProdAddChar_nontrivial [Nontrivial E] :
    ∃ (g : Multiplicative (ℤ × ℤ))
      (w : E × (⨁ _ : (Finset.univ : Finset Bool), E)),
      multiAddCharExtRep 1 (Finset.univ : Finset Bool) (boolZProdAddChar E) g w ≠ w := by
  let τ₀ : (Finset.univ : Finset Bool) := ⟨false, Finset.mem_univ false⟩
  let g₀ : Multiplicative (ℤ × ℤ) := Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))
  let η₀ := multiAddCharExtDirInl 1 (Finset.univ : Finset Bool) (boolZProdAddChar E) τ₀
  refine ⟨g₀, η₀ (0, 1), fun h ↦ ?_⟩
  have hdir : multiAddCharExtRep 1 (Finset.univ : Finset Bool) (boolZProdAddChar E) g₀ (η₀ (0, 1)) =
      η₀ (addCharExtRep 1 (boolZProdAddChar E false) g₀ (0, 1)) :=
    (LinearMap.congr_fun (η₀.isIntertwining' g₀) (0, 1)).symm
  rw [hdir] at h
  have hfst := congrArg Prod.fst h
  simp only [η₀, τ₀, g₀, multiAddCharExtDirInl_apply, addCharExtRep_apply, MonoidHom.one_apply,
    Units.val_one, boolZProdAddChar_false, toMul_ofMul, toAdd_ofAdd] at hfst
  simp at hfst

/-- Over any nontrivial commutative ring `E`, the two-directional amalgamated pushout
representation over `S = (Finset.univ : Finset Bool)` (`S.card = 2`) and group
`Multiplicative (ℤ × ℤ)` has non-split directional summands and a nontrivial pushout action. -/
theorem exists_two_card_nonsplit_amalgamatedPushout [Nontrivial E] :
    ∃ (S : Finset Bool) (ψ : Bool → (Additive (Multiplicative (ℤ × ℤ)) →+ E)),
      S.card = 2 ∧
      (∀ τ : S, ¬ ∃ r : (addCharExtRep 1 (ψ τ.1)).IntertwiningMap (ofLinearCharacter 1),
        r.comp (addCharExtInl 1 (ψ τ.1)) = IntertwiningMap.id _) ∧
      (∃ (g : Multiplicative (ℤ × ℤ))
        (z : IndexedAmalgamatedSum fun τ : S ↦ addCharExtInl 1 (ψ τ.1)),
        indexedAmalgamatedSum (fun τ : S ↦ addCharExtInl 1 (ψ τ.1)) g z ≠ z) ∧
      (∃ (g : Multiplicative (ℤ × ℤ)) (w : E × (⨁ _ : S, E)),
        multiAddCharExtRep 1 S ψ g w ≠ w) := by
  refine ⟨Finset.univ, boolZProdAddChar E, rfl, not_exists_retraction_boolZProdAddChar E, ?_,
    multiAddCharExtRep_boolZProdAddChar_nontrivial E⟩
  rcases multiAddCharExtRep_boolZProdAddChar_nontrivial E with ⟨g₀, w₀, hw₀⟩
  let τ₀ : (Finset.univ : Finset Bool) := ⟨false, Finset.mem_univ false⟩
  let f := fun τ : (Finset.univ : Finset Bool) ↦ addCharExtInl 1 (boolZProdAddChar E τ.1)
  let e := multiAddCharExtAmalgamatedEquiv 1 (Finset.univ : Finset Bool) (boolZProdAddChar E) τ₀
  refine ⟨g₀, e.symm w₀, fun hz ↦ hw₀ ?_⟩
  have hcomm := LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g₀) (e.symm w₀)
  change e (indexedAmalgamatedSum f g₀ (e.symm w₀)) =
    multiAddCharExtRep 1 (Finset.univ : Finset Bool) (boolZProdAddChar E) g₀ (e (e.symm w₀))
    at hcomm
  rw [hz, e.apply_symm_apply] at hcomm
  exact hcomm.symm

end NonVacuityWitnesses

end Representation

end
