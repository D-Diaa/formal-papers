module

public import PaperLib.RepresentationTheory.RepresentationRing.Augmentation
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import TauCeti.GroupTheory.OrderOfElement.PPart

import TauCeti.RepresentationTheory.Induction.Brauer.PSection
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import TauCeti.RepresentationTheory.RepresentationRing.Injective

/-!
# The Prime Spectrum of the Representation Ring and the Cyclotomic Galois Action

For a finite group $G$ and a field $K$, every virtual character value $\chi_{K, G}(x)(s)$ lies in
the ring of algebraic integers $\mathcal{O}_K$ of $K$. Evaluation at $s \in G$ defines ring
homomorphisms $\mathrm{ev}_s : R_K(G) \to+* \mathcal{O}_K$ and
$\phi_s : \mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G) \to+* \mathcal{O}_K$, giving prime ideals
$P_{s, \mathfrak{q}} = \phi_s^{-1}(\mathfrak{q})$ and
$\mathfrak{p}_{s, \mathfrak{q}} = \mathrm{ev}_s^{-1}(\mathfrak{q})$ for
$\mathfrak{q} \in \mathrm{Spec}(\mathcal{O}_K)$.

When $K/\mathbb{Q}$ is an $m$-th cyclotomic extension with $\exp(G) \mid m$, scalar extension
identifies $R_K(G)$ with $R_L(G)$ for every algebraically closed extension $L/K$, and this module
establishes Serre's structure theorem for $\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G))$
and $\mathrm{Spec}(R_K(G))$ together with the cyclotomic Galois action of
$\Gamma = \mathrm{Gal}(K/\mathbb{Q}) \simeq^* (\mathbb{Z}/m\mathbb{Z})^\times$, plus concrete
nontrivial witnesses on $C_3$.

## Main declarations

* `TauCeti.repRingEvalInt`, `TauCeti.repRingToTensor`, `TauCeti.repRingTensorEval`,
  `TauCeti.repRingTensorPrime`, `TauCeti.repRingPrime`: integral character evaluation, extended
  evaluation, and prime ideals $P_{s, \mathfrak{q}}$ and $\mathfrak{p}_{s, \mathfrak{q}}$.
* `TauCeti.existsUnique_repRingCharacter_of_isPrimitiveRoot`,
  `TauCeti.repRingBaseChange_bijective_of_isPrimitiveRoot`,
  `TauCeti.repRingEquivOfIsPrimitiveRoot`, `TauCeti.repRingEquivOfIsPrimitiveRoot_toRingHom`,
  `TauCeti.repRingEquivOfIsPrimitiveRoot_apply`,
  `TauCeti.repRingCharacter_repRingEquivOfIsPrimitiveRoot_symm_apply`,
  `TauCeti.repRingEquivOfIsPrimitiveRoot_of`: Brauer splitting ring isomorphism
  $R_K(G) \simeq+* R_L(G)$ with explicit forward map `TauCeti.repRingBaseChange L`.
* `TauCeti.galActIntRing`, `TauCeti.galActRepRingTensor`, `TauCeti.galActSpecIntRing`,
  `TauCeti.galActSpecIntRing_symm`, `TauCeti.galActSpecRepRingTensor`,
  `TauCeti.galActSpecRepRingTensor_symm`, `TauCeti.map_repRingEvalInt_eq_of_map_zeta`,
  `TauCeti.galActIntRing_repRingEvalInt`, `TauCeti.galActSpecRepRingTensor_repRingTensorPrime`,
  `TauCeti.repRingEvalInt_sub_pFreePart_mem`, `TauCeti.repRingTensorPrime_pFreePart_eq`: Galois
  actions, eigenspace power-map law, Galois equivariance, and Frobenius $p$-regular congruence.
* `TauCeti.repRingToTensor_injective`, `TauCeti.fixedPoints_galActRepRingTensor_eq_range`,
  `TauCeti.isIntegral_repRingToTensor`, `TauCeti.comap_repRingToTensor_surjective`,
  `TauCeti.comap_repRingToTensor_eq_iff`, `TauCeti.isMaximal_repRingTensorPrime_of_ne_bot`:
  fixed-subring theorem, integrality, $\Gamma$-orbit space, and maximality over nonzero primes.
* `TauCeti.exists_eq_repRingTensorPrime`, `TauCeti.exists_eq_repRingPrime`,
  `TauCeti.repRingTensorPrime_le_iff`, `TauCeti.repRingTensorPrime_eq_iff`,
  `TauCeti.repRingTensorPrime_bot_eq_iff`, `TauCeti.repRingTensorPrime_eq_iff_of_charP`,
  `TauCeti.isMin_repRingTensorPrime_bot`, `TauCeti.repRingPrime_eq_iff`,
  `TauCeti.repRingPrime_bot_eq_iff`, `TauCeti.spec_repRing_and_galois_action`: structure theorem
  for $\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G))$ and $\mathrm{Spec}(R_K(G))$.
* `TauCeti.repRingTensorPrime_zmod_three_pairwise_ne`,
  `TauCeti.galActSpecRepRingTensor_zmod_three_nontrivial`,
  `TauCeti.repRingPrime_zmod_three_orbit_collapse`,
  `TauCeti.exists_prime_zmod_three_collapse_and_separation`: concrete $C_3$ witnesses.
-/

public section

open CategoryTheory NumberField
open scoped NumberField TensorProduct

namespace TauCeti

universe u v

/-! ### Integral character evaluation, extended evaluation, and prime ideals -/

section EvaluationAndPrimes

variable {K : Type u} {G : Type v} [Field K]

variable (K G) in
/-- Canonical homomorphism $\iota : R_K(G) \to+* \mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$
sending $x \mapsto 1 \otimes x$. -/
noncomputable def repRingToTensor [Monoid G] : repRing K G →+* 𝓞 K ⊗[ℤ] repRing K G :=
  Algebra.TensorProduct.includeRight.toRingHom

theorem repRingToTensor_def [Monoid G] :
    repRingToTensor K G = Algebra.TensorProduct.includeRight.toRingHom := (rfl)

@[simp, grind =]
theorem repRingToTensor_apply [Monoid G] (x : repRing K G) :
    repRingToTensor K G x = (1 : 𝓞 K) ⊗ₜ[ℤ] x := (rfl)

variable [Group G] [Finite G]

/-- Every virtual character value $\chi_{K, G}(x)(s)$ of a finite group $G$ over any field $K$ is
integral over $\mathbb{Z}$. -/
theorem isIntegral_repRingCharacter_apply (x : repRing K G) (s : G) :
    IsIntegral ℤ (repRingCharacter K G x s) := by
  induction x using SplitK0.induction_on with
  | zero => simp [isIntegral_zero]
  | of V =>
    rw [repRingCharacter_of, ← FDRep.character_ρ]
    exact Representation.isIntegral_char V.ρ (orderOf_pos s).ne' (pow_orderOf_eq_one s)
  | add a b ha hb => simpa only [map_add, Pi.add_apply] using ha.add hb
  | neg a ha => simpa only [map_neg, Pi.neg_apply] using ha.neg

variable (K G) in
/-- Integral character evaluation $\mathrm{ev}_s : R_K(G) \to+* \mathcal{O}_K$ sending
$x \mapsto \chi_{K, G}(x)(s)$. -/
noncomputable def repRingEvalInt (s : G) : repRing K G →+* 𝓞 K where
  toFun x := ⟨repRingCharacter K G x s, isIntegral_repRingCharacter_apply x s⟩
  map_one' := RingOfIntegers.ext (show repRingCharacter K G 1 s = 1 by simp)
  map_mul' x y := RingOfIntegers.ext
    (show repRingCharacter K G (x * y) s = repRingCharacter K G x s * repRingCharacter K G y s by
      simp)
  map_zero' := RingOfIntegers.ext (show repRingCharacter K G 0 s = 0 by simp)
  map_add' x y := RingOfIntegers.ext
    (show repRingCharacter K G (x + y) s = repRingCharacter K G x s + repRingCharacter K G y s by
      simp)

@[simp, grind =]
theorem coe_repRingEvalInt_apply (s : G) (x : repRing K G) :
    (repRingEvalInt K G s x : K) = repRingCharacter K G x s := (rfl)

theorem algebraMap_repRingEvalInt_apply (s : G) (x : repRing K G) :
    algebraMap (𝓞 K) K (repRingEvalInt K G s x) = repRingCharacter K G x s := (rfl)

@[simp, grind =]
theorem repRingEvalInt_conj (s g : G) (x : repRing K G) :
    repRingEvalInt K G (g * s * g⁻¹) x = repRingEvalInt K G s x :=
  RingOfIntegers.ext (repRingCharacter_conj x s g)

/-- Integral character evaluation is invariant under conjugacy in $G$. -/
theorem repRingEvalInt_eq_of_isConj {s t : G} (h : IsConj s t) (x : repRing K G) :
    repRingEvalInt K G s x = repRingEvalInt K G t x := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (repRingEvalInt_conj s g x).symm

/-- In characteristic zero, a virtual representation of a finite group is determined by its
integral character evaluations across $G$. -/
theorem repRingEvalInt_ext_iff [CharZero K] {x y : repRing K G} :
    (∀ s : G, repRingEvalInt K G s x = repRingEvalInt K G s y) ↔ x = y :=
  ⟨fun h ↦ repRingCharacter_injective (funext fun s ↦ congrArg Subtype.val (h s)),
    fun h _ ↦ h ▸ rfl⟩

variable (K G) in
/-- Extended evaluation $\phi_s : \mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G) \to+* \mathcal{O}_K$
sending $a \otimes x \mapsto a \cdot \mathrm{ev}_s(x)$. -/
noncomputable def repRingTensorEval (s : G) : (𝓞 K ⊗[ℤ] repRing K G) →+* 𝓞 K :=
  (Algebra.TensorProduct.lift (AlgHom.id ℤ (𝓞 K)) (repRingEvalInt K G s).toIntAlgHom
    fun _ _ ↦ Commute.all _ _).toRingHom

theorem repRingTensorEval_def (s : G) :
    repRingTensorEval K G s =
      (Algebra.TensorProduct.lift (AlgHom.id ℤ (𝓞 K)) (repRingEvalInt K G s).toIntAlgHom
        fun _ _ ↦ Commute.all _ _).toRingHom := (rfl)

@[simp, grind =]
theorem repRingTensorEval_tmul (s : G) (a : 𝓞 K) (x : repRing K G) :
    repRingTensorEval K G s (a ⊗ₜ[ℤ] x) = a * repRingEvalInt K G s x :=
  Algebra.TensorProduct.lift_tmul _ _ _ a x

@[simp, grind =]
theorem repRingTensorEval_comp_repRingToTensor (s : G) :
    (repRingTensorEval K G s).comp (repRingToTensor K G) = repRingEvalInt K G s := by
  ext x; simp

@[grind =]
theorem repRingTensorEval_repRingToTensor (s : G) (x : repRing K G) :
    repRingTensorEval K G s (repRingToTensor K G x) = repRingEvalInt K G s x := by
  simp

/-- Extended evaluation $\phi_s$ is surjective, with right inverse $a \mapsto a \otimes 1$. -/
theorem repRingTensorEval_surjective (s : G) : Function.Surjective (repRingTensorEval K G s) :=
  fun a ↦ ⟨a ⊗ₜ[ℤ] 1, by simp⟩

@[simp, grind =]
theorem repRingTensorEval_conj (s g : G) (z : 𝓞 K ⊗[ℤ] repRing K G) :
    repRingTensorEval K G (g * s * g⁻¹) z = repRingTensorEval K G s z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add u v hu hv => simp [hu, hv]

/-- Extended evaluation is invariant under conjugacy in $G$. -/
theorem repRingTensorEval_eq_of_isConj {s t : G} (h : IsConj s t) (z : 𝓞 K ⊗[ℤ] repRing K G) :
    repRingTensorEval K G s z = repRingTensorEval K G t z := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (repRingTensorEval_conj s g z).symm

/-- For a finite group over a characteristic-zero field, $R_K(G) \to+*
\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$ is injective. -/
theorem repRingToTensor_injective [CharZero K] : Function.Injective (repRingToTensor K G) :=
  fun _ _ hxy ↦ repRingEvalInt_ext_iff.mp fun s ↦ by
    simpa only [repRingTensorEval_repRingToTensor] using congrArg (repRingTensorEval K G s) hxy

variable (K G) in
/-- Prime ideal $P_{s, \mathfrak{q}} = \phi_s^{-1}(\mathfrak{q})$ in
$\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G))$. -/
noncomputable def repRingTensorPrime (s : G) (q : PrimeSpectrum (𝓞 K)) :
    PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G) :=
  PrimeSpectrum.comap (repRingTensorEval K G s) q

theorem repRingTensorPrime_def (s : G) (q : PrimeSpectrum (𝓞 K)) :
    repRingTensorPrime K G s q = PrimeSpectrum.comap (repRingTensorEval K G s) q := (rfl)

@[simp, grind =]
theorem mem_repRingTensorPrime_iff (s : G) (q : PrimeSpectrum (𝓞 K))
    (z : 𝓞 K ⊗[ℤ] repRing K G) :
    z ∈ (repRingTensorPrime K G s q).asIdeal ↔ repRingTensorEval K G s z ∈ q.asIdeal :=
  Iff.rfl

variable (K G) in
/-- Prime ideal $\mathfrak{p}_{s, \mathfrak{q}} = \mathrm{ev}_s^{-1}(\mathfrak{q})$ in
$\mathrm{Spec}(R_K(G))$. -/
noncomputable def repRingPrime (s : G) (q : PrimeSpectrum (𝓞 K)) : PrimeSpectrum (repRing K G) :=
  PrimeSpectrum.comap (repRingEvalInt K G s) q

theorem repRingPrime_def (s : G) (q : PrimeSpectrum (𝓞 K)) :
    repRingPrime K G s q = PrimeSpectrum.comap (repRingEvalInt K G s) q := (rfl)

@[simp, grind =]
theorem mem_repRingPrime_iff (s : G) (q : PrimeSpectrum (𝓞 K)) (x : repRing K G) :
    x ∈ (repRingPrime K G s q).asIdeal ↔ repRingEvalInt K G s x ∈ q.asIdeal :=
  Iff.rfl

/-- Contraction along $\iota : R_K(G) \to+* \mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$ carries
$P_{s, \mathfrak{q}}$ to $\mathfrak{p}_{s, \mathfrak{q}}$. -/
@[simp, grind =]
theorem comap_repRingToTensor_repRingTensorPrime (s : G) (q : PrimeSpectrum (𝓞 K)) :
    PrimeSpectrum.comap (repRingToTensor K G) (repRingTensorPrime K G s q) =
      repRingPrime K G s q := by
  rw [repRingTensorPrime_def, ← PrimeSpectrum.comap_comp_apply,
    repRingTensorEval_comp_repRingToTensor, ← repRingPrime_def]

/-- Conjugate elements determine the same prime ideal $P_{s, \mathfrak{q}}$. -/
theorem repRingTensorPrime_eq_of_isConj {s t : G} (h : IsConj s t) (q : PrimeSpectrum (𝓞 K)) :
    repRingTensorPrime K G s q = repRingTensorPrime K G t q := by
  ext z; simp only [mem_repRingTensorPrime_iff, repRingTensorEval_eq_of_isConj h z]

/-- Conjugate elements determine the same prime ideal $\mathfrak{p}_{s, \mathfrak{q}}$. -/
theorem repRingPrime_eq_of_isConj {s t : G} (h : IsConj s t) (q : PrimeSpectrum (𝓞 K)) :
    repRingPrime K G s q = repRingPrime K G t q := by
  ext x; simp only [mem_repRingPrime_iff, repRingEvalInt_eq_of_isConj h x]

private theorem repRingTensorEval_sub_mem {s t : G} {I : Ideal (𝓞 K)}
    (h : ∀ x : repRing K G, repRingEvalInt K G s x - repRingEvalInt K G t x ∈ I)
    (z : 𝓞 K ⊗[ℤ] repRing K G) :
    repRingTensorEval K G s z - repRingTensorEval K G t z ∈ I := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [repRingTensorEval_tmul, ← mul_sub]
    exact I.mul_mem_left a (h x)
  | add u v hu hv =>
    have heq : repRingTensorEval K G s (u + v) - repRingTensorEval K G t (u + v) =
        (repRingTensorEval K G s u - repRingTensorEval K G t u) +
          (repRingTensorEval K G s v - repRingTensorEval K G t v) := by
      simp only [map_add]; ring
    rw [heq]; exact I.add_mem hu hv

/-- Inclusion $P_{s, \mathfrak{q}} \le P_{t, \mathfrak{q}'}$ reduces to $\mathfrak{q} \le
\mathfrak{q}'$ together with $\mathrm{ev}_s(x) - \mathrm{ev}_t(x) \in \mathfrak{q}'$ for all
$x \in R_K(G)$. -/
theorem repRingTensorPrime_le_iff_forall_sub_mem {s t : G} {q q' : PrimeSpectrum (𝓞 K)} :
    repRingTensorPrime K G s q ≤ repRingTensorPrime K G t q' ↔
      q ≤ q' ∧ ∀ x : repRing K G, repRingEvalInt K G s x - repRingEvalInt K G t x ∈ q'.asIdeal := by
  refine ⟨fun hle ↦ ⟨fun a ha ↦ ?_, fun x ↦ ?_⟩, fun ⟨hq, hsub⟩ z hz ↦ ?_⟩
  · simpa using hle (show a ⊗ₜ[ℤ] (1 : repRing K G) ∈ (repRingTensorPrime K G s q).asIdeal by
      simpa using ha)
  · simpa using hle (show (repRingEvalInt K G s x) ⊗ₜ[ℤ] (1 : repRing K G) - (1 : 𝓞 K) ⊗ₜ[ℤ] x ∈
      (repRingTensorPrime K G s q).asIdeal by simp [q.asIdeal.zero_mem])
  · have htz : repRingTensorEval K G t z = repRingTensorEval K G s z -
        (repRingTensorEval K G s z - repRingTensorEval K G t z) := by ring
    rw [mem_repRingTensorPrime_iff, htz]
    exact q'.asIdeal.sub_mem (hq hz) (repRingTensorEval_sub_mem hsub z)

end EvaluationAndPrimes

/-! ### Brauer splitting ring isomorphism -/

section BrauerSplitting

variable {K L : Type u} {G : Type v} [Field K] [Field L] [Algebra K L] [CharZero K]
  [IsAlgClosed L] [Group G] [Finite G]

private structure SmallCopy (n : ℕ) : Type u where
  val : Fin n

private theorem exponent_eq_of_mulEquiv {H₁ H₂ : Type*} [Monoid H₁] [Monoid H₂]
    (e : H₁ ≃* H₂) : Monoid.exponent H₁ = Monoid.exponent H₂ := by
  have hiff : ∀ n : ℕ, (∀ g : H₁, g ^ n = 1) ↔ (∀ h : H₂, h ^ n = 1) := fun n ↦
    ⟨fun h x ↦ by simpa [map_pow] using congrArg e (h (e.symm x)),
      fun h x ↦ e.injective (by simpa [map_pow] using h (e x))⟩
  exact Nat.dvd_antisymm
    (Monoid.exponent_dvd_of_forall_pow_eq_one ((hiff _).mpr Monoid.pow_exponent_eq_one))
    (Monoid.exponent_dvd_of_forall_pow_eq_one ((hiff _).mp Monoid.pow_exponent_eq_one))

/-- **Brauer splitting descent on representation rings.** If a characteristic-zero field $K$
contains a primitive $n$-th root of unity with $\exp(G) \mid n$, then every virtual representation
$y \in R_L(G)$ over an algebraically closed extension $L/K$ descends uniquely to $x \in R_K(G)$
whose character extends to $\chi_{L, G}(y)$. -/
theorem existsUnique_repRingCharacter_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (y : repRing L G) :
    ∃! x : repRing K G, ∀ g : G,
      repRingCharacter L G y g = algebraMap K L (repRingCharacter K G x g) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let G₀ := SmallCopy.{u} (Nat.card G)
  let e : G₀ ≃ G :=
    ⟨fun x ↦ (Finite.equivFin G).symm x.val, fun g ↦ ⟨Finite.equivFin G g⟩,
      fun ⟨_⟩ ↦ by simp, fun _ ↦ by simp⟩
  let : Group G₀ := e.group
  have : Finite G₀ := Finite.of_equiv G e.symm
  let eMul : G₀ ≃* G := e.mulEquiv
  have hG₀ : Monoid.exponent G₀ ∣ n := by rwa [exponent_eq_of_mulEquiv eMul]
  let y₀ : repRing L G₀ := repRingRes L eMul.toMonoidHom y
  have hmem : repRingCharacter L G₀ y₀ ∈ virtualCharacters L G₀ :=
    repRingCharacter_mem_virtualCharacters y₀
  rw [virtualCharacters_eq_map_of_isPrimitiveRoot (K := K) (L := L) (G := G₀) hζ hG₀,
    AddSubgroup.mem_map] at hmem
  obtain ⟨f, hf, hfeq⟩ := hmem
  obtain ⟨x₀, hx₀⟩ := mem_range_repRingCharacter_iff.mpr hf
  have hdesc : ∀ g : G, repRingCharacter L G y g =
      algebraMap K L (repRingCharacter K G (repRingRes K eMul.symm.toMonoidHom x₀) g) := fun g ↦ by
    have h1 := congrFun hfeq (eMul.symm g)
    change algebraMap K L (f (eMul.symm g)) = repRingCharacter L G₀ y₀ (eMul.symm g) at h1
    have hchar : algebraMap K L (f (eMul.symm g)) = repRingCharacter L G y g := by
      simpa only [y₀, repRingCharacter_repRingRes_apply, MulEquiv.coe_toMonoidHom,
        MulEquiv.apply_symm_apply] using h1
    have h2 := congrFun hx₀ (eMul.symm g)
    change repRingCharacter K G₀ x₀ (eMul.symm g) = f (eMul.symm g) at h2
    have hx₀' : repRingCharacter K G (repRingRes K eMul.symm.toMonoidHom x₀) g =
        f (eMul.symm g) := by
      simpa only [repRingCharacter_repRingRes_apply, MulEquiv.coe_toMonoidHom] using h2
    rw [hx₀', hchar]
  exact ⟨repRingRes K eMul.symm.toMonoidHom x₀, hdesc, fun x' hx' ↦ repRingCharacter_injective
    (funext fun g ↦ (algebraMap K L).injective ((hx' g).symm.trans (hdesc g)))⟩

/-- **Brauer splitting bijectivity**: if $K$ has characteristic zero and contains a primitive
$n$-th root of unity with $\exp(G) \mid n$, then scalar extension
`TauCeti.repRingBaseChange L : repRing K G →+* repRing L G` to any algebraically closed extension
$L/K$ is bijective. -/
theorem repRingBaseChange_bijective_of_isPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    Function.Bijective (repRingBaseChange (k := K) L (G := G)) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  refine ⟨repRingBaseChange_injective L, fun y ↦ ?_⟩
  obtain ⟨x, hx, -⟩ := existsUnique_repRingCharacter_of_isPrimitiveRoot (L := L) hζ hG y
  refine ⟨x, repRingCharacter_injective (funext fun g ↦ ?_)⟩
  rw [repRingCharacter_repRingBaseChange_apply, hx g]

/-- **Brauer splitting ring isomorphism** $R_K(G) \simeq+* R_L(G)$ with explicit forward map
`TauCeti.repRingBaseChange L` whenever $K$ has characteristic zero, contains a primitive $n$-th
root of unity with $\exp(G) \mid n$, and $L/K$ is algebraically closed. -/
noncomputable def repRingEquivOfIsPrimitiveRoot {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    repRing K G ≃+* repRing L G :=
  RingEquiv.ofBijective (repRingBaseChange (k := K) L (G := G))
    (repRingBaseChange_bijective_of_isPrimitiveRoot (L := L) hζ hG)

@[grind =]
theorem repRingEquivOfIsPrimitiveRoot_toRingHom {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) :
    (repRingEquivOfIsPrimitiveRoot (L := L) hζ hG).toRingHom =
      repRingBaseChange (k := K) L (G := G) := (rfl)

@[simp, grind =]
theorem repRingEquivOfIsPrimitiveRoot_apply {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (x : repRing K G) :
    repRingEquivOfIsPrimitiveRoot (L := L) hζ hG x = repRingBaseChange L x := (rfl)

@[grind =]
theorem repRingCharacter_repRingEquivOfIsPrimitiveRoot_apply {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (x : repRing K G) (g : G) :
    repRingCharacter L G (repRingEquivOfIsPrimitiveRoot (L := L) hζ hG x) g =
      algebraMap K L (repRingCharacter K G x g) :=
  repRingCharacter_repRingBaseChange_apply L x g

@[simp, grind =]
theorem repRingCharacter_repRingEquivOfIsPrimitiveRoot_symm_apply {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (y : repRing L G) (g : G) :
    algebraMap K L
      (repRingCharacter K G ((repRingEquivOfIsPrimitiveRoot (L := L) hζ hG).symm y) g) =
      repRingCharacter L G y g := by
  rw [← repRingCharacter_repRingBaseChange_apply, ← repRingEquivOfIsPrimitiveRoot_apply hζ hG,
    RingEquiv.apply_symm_apply]

@[grind =]
theorem repRingEquivOfIsPrimitiveRoot_of {n : ℕ} [NeZero n] {ζ : K}
    (hζ : IsPrimitiveRoot ζ n) (hG : Monoid.exponent G ∣ n) (V : FDRep K G) :
    repRingEquivOfIsPrimitiveRoot (L := L) hζ hG (SplitK0.of V) =
      SplitK0.of (FDRep.of (Representation.baseChange L V.ρ)) :=
  repRingBaseChange_of L V

end BrauerSplitting

/-! ### Cyclotomic Galois action, power-map law, and Frobenius congruence -/

section GaloisAction

variable {K : Type u} {G : Type v} [Field K] [CharZero K]

variable (K) in
/-- Restriction of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ to the ring of integers
$\mathcal{O}_K$. -/
noncomputable def galActIntRing (σ : K ≃ₐ[ℚ] K) : 𝓞 K ≃+* 𝓞 K :=
  NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv

theorem galActIntRing_def (σ : K ≃ₐ[ℚ] K) :
    galActIntRing K σ = NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv := (rfl)

@[simp, grind =]
theorem coe_galActIntRing_apply (σ : K ≃ₐ[ℚ] K) (a : 𝓞 K) :
    (galActIntRing K σ a : K) = σ (a : K) := (rfl)

@[simp] theorem galActIntRing_one : galActIntRing K 1 = RingEquiv.refl (𝓞 K) := by ext; rfl

@[simp]
theorem galActIntRing_mul (σ τ : K ≃ₐ[ℚ] K) :
    galActIntRing K (σ * τ) = (galActIntRing K τ).trans (galActIntRing K σ) := by ext; rfl

@[simp]
theorem galActIntRing_symm (σ : K ≃ₐ[ℚ] K) :
    (galActIntRing K σ).symm = galActIntRing K σ⁻¹ := by ext; rfl

private noncomputable def galActIntAlgEquiv (σ : K ≃ₐ[ℚ] K) : 𝓞 K ≃ₐ[ℤ] 𝓞 K :=
  { galActIntRing K σ with commutes' := fun _ ↦ by simp }

variable (K G) in
/-- Action of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ on $\mathcal{O}_K \otimes_{\mathbb{Z}}
R_K(G)$ via $\sigma \otimes \mathrm{id}$. -/
noncomputable def galActRepRingTensor [Monoid G] (σ : K ≃ₐ[ℚ] K) :
    (𝓞 K ⊗[ℤ] repRing K G) ≃+* (𝓞 K ⊗[ℤ] repRing K G) :=
  (Algebra.TensorProduct.congr (galActIntAlgEquiv σ)
    (AlgEquiv.refl : repRing K G ≃ₐ[ℤ] repRing K G)).toRingEquiv

@[simp, grind =]
theorem galActRepRingTensor_tmul [Monoid G] (σ : K ≃ₐ[ℚ] K) (a : 𝓞 K) (x : repRing K G) :
    galActRepRingTensor K G σ (a ⊗ₜ[ℤ] x) = galActIntRing K σ a ⊗ₜ[ℤ] x := (rfl)

@[grind =]
theorem galActRepRingTensor_repRingToTensor [Monoid G] (σ : K ≃ₐ[ℚ] K) (x : repRing K G) :
    galActRepRingTensor K G σ (repRingToTensor K G x) = repRingToTensor K G x := by
  change galActIntRing K σ 1 ⊗ₜ[ℤ] x = (1 : 𝓞 K) ⊗ₜ[ℤ] x; rw [map_one]

@[simp]
theorem galActRepRingTensor_one [Monoid G] :
    galActRepRingTensor K G 1 = RingEquiv.refl (𝓞 K ⊗[ℤ] repRing K G) := by
  ext z; induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add u v hu hv => simp [hu, hv]

@[simp]
theorem galActRepRingTensor_mul [Monoid G] (σ τ : K ≃ₐ[ℚ] K) :
    galActRepRingTensor K G (σ * τ) =
      (galActRepRingTensor K G τ).trans (galActRepRingTensor K G σ) := by
  ext z; induction z using TensorProduct.inductionOn with
  | tmul a x => simp
  | add u v hu hv => simp [hu, hv]

@[simp]
theorem galActRepRingTensor_symm [Monoid G] (σ : K ≃ₐ[ℚ] K) :
    (galActRepRingTensor K G σ).symm = galActRepRingTensor K G σ⁻¹ := by
  ext z; apply (galActRepRingTensor K G σ).injective; rw [RingEquiv.apply_symm_apply]
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    rw [galActRepRingTensor_tmul, galActRepRingTensor_tmul, ← galActIntRing_symm,
      RingEquiv.apply_symm_apply]
  | add u v hu hv => rw [map_add, map_add, ← hu, ← hv]

variable (K) in
/-- Left action of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ on $\mathrm{Spec}(\mathcal{O}_K)$
sending $\mathfrak{q} \mapsto \sigma(\mathfrak{q})$. -/
noncomputable def galActSpecIntRing (σ : K ≃ₐ[ℚ] K) :
    PrimeSpectrum (𝓞 K) ≃o PrimeSpectrum (𝓞 K) :=
  PrimeSpectrum.comapEquiv (galActIntRing K σ)

theorem galActSpecIntRing_def (σ : K ≃ₐ[ℚ] K) :
    galActSpecIntRing K σ = PrimeSpectrum.comapEquiv (galActIntRing K σ) := (rfl)

@[simp, grind =]
theorem mem_galActSpecIntRing_iff (σ : K ≃ₐ[ℚ] K) (q : PrimeSpectrum (𝓞 K)) (a : 𝓞 K) :
    a ∈ (galActSpecIntRing K σ q).asIdeal ↔ galActIntRing K σ⁻¹ a ∈ q.asIdeal := by
  change (galActIntRing K σ).symm a ∈ q.asIdeal ↔ _; rw [galActIntRing_symm]

@[grind =]
theorem galActSpecIntRing_bot (σ : K ≃ₐ[ℚ] K) : galActSpecIntRing K σ ⊥ = ⊥ := by
  ext a; simp only [mem_galActSpecIntRing_iff, PrimeSpectrum.asIdeal_bot, Ideal.mem_bot]
  exact map_eq_zero_iff (galActIntRing K σ⁻¹) (galActIntRing K σ⁻¹).injective

@[simp]
theorem galActSpecIntRing_one (q : PrimeSpectrum (𝓞 K)) : galActSpecIntRing K 1 q = q := by
  ext a; simp

@[simp]
theorem galActSpecIntRing_mul (σ τ : K ≃ₐ[ℚ] K) (q : PrimeSpectrum (𝓞 K)) :
    galActSpecIntRing K (σ * τ) q = galActSpecIntRing K σ (galActSpecIntRing K τ q) := by
  ext a
  simp only [mem_galActSpecIntRing_iff, mul_inv_rev, galActIntRing_mul, RingEquiv.trans_apply]

@[simp]
theorem galActSpecIntRing_symm (σ : K ≃ₐ[ℚ] K) :
    (galActSpecIntRing K σ).symm = galActSpecIntRing K σ⁻¹ :=
  DFunLike.ext _ _ fun q ↦ (galActSpecIntRing K σ).injective (by
    rw [OrderIso.apply_symm_apply, ← galActSpecIntRing_mul, mul_inv_cancel, galActSpecIntRing_one])

variable (K G) in
/-- Left action of $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$ on
$\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G))$ sending $P \mapsto \sigma(P)$. -/
noncomputable def galActSpecRepRingTensor [Monoid G] (σ : K ≃ₐ[ℚ] K) :
    PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G) ≃o PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G) :=
  PrimeSpectrum.comapEquiv (galActRepRingTensor K G σ)

theorem galActSpecRepRingTensor_def [Monoid G] (σ : K ≃ₐ[ℚ] K) :
    galActSpecRepRingTensor K G σ = PrimeSpectrum.comapEquiv (galActRepRingTensor K G σ) := (rfl)

@[simp, grind =]
theorem mem_galActSpecRepRingTensor_iff [Monoid G] (σ : K ≃ₐ[ℚ] K)
    (P : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G)) (z : 𝓞 K ⊗[ℤ] repRing K G) :
    z ∈ (galActSpecRepRingTensor K G σ P).asIdeal ↔
      galActRepRingTensor K G σ⁻¹ z ∈ P.asIdeal := by
  change (galActRepRingTensor K G σ).symm z ∈ P.asIdeal ↔ _; rw [galActRepRingTensor_symm]

@[simp]
theorem galActSpecRepRingTensor_one [Monoid G] (P : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G)) :
    galActSpecRepRingTensor K G 1 P = P := by ext z; simp

@[simp]
theorem galActSpecRepRingTensor_mul [Monoid G] (σ τ : K ≃ₐ[ℚ] K)
    (P : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G)) :
    galActSpecRepRingTensor K G (σ * τ) P =
      galActSpecRepRingTensor K G σ (galActSpecRepRingTensor K G τ P) := by
  ext z; simp only [mem_galActSpecRepRingTensor_iff, mul_inv_rev, galActRepRingTensor_mul,
    RingEquiv.trans_apply]

@[simp]
theorem galActSpecRepRingTensor_symm [Monoid G] (σ : K ≃ₐ[ℚ] K) :
    (galActSpecRepRingTensor K G σ).symm = galActSpecRepRingTensor K G σ⁻¹ :=
  DFunLike.ext _ _ fun P ↦ (galActSpecRepRingTensor K G σ).injective (by
    rw [OrderIso.apply_symm_apply, ← galActSpecRepRingTensor_mul, mul_inv_cancel,
      galActSpecRepRingTensor_one])

end GaloisAction

section PowerMapAndFrobenius

variable {K : Type u} {G : Type v} [Field K] [CharZero K] [Group G] [Finite G]
  {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K]

/-- **Eigenspace power-map law.** If $K/\mathbb{Q}$ is an $m$-th cyclotomic extension with
$\exp(G) \mid m$ and $\alpha, \beta : \mathcal{O}_K \to+* R$ satisfy
$\alpha(\zeta_A) = \beta(\zeta_A)^r$, then $\alpha(\mathrm{ev}_s(x)) =
\beta(\mathrm{ev}_{s^r}(x))$ for all $x \in R_K(G)$ and $s \in G$. -/
theorem map_repRingEvalInt_eq_of_map_zeta (hG : Monoid.exponent G ∣ m)
    {R : Type*} [CommRing R] (α β : 𝓞 K →+* R) {r : ℕ}
    (hζ : α (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger =
      β (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger ^ r)
    (s : G) (x : repRing K G) :
    α (repRingEvalInt K G s x) = β (repRingEvalInt K G (s ^ r) x) := by
  classical
  induction x using SplitK0.induction_on with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | neg a ha => simp [ha]
  | of V =>
    let L := AlgebraicClosure K
    have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    let ζA : 𝓞 K := (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger
    have hζL : IsPrimitiveRoot (algebraMap K L (IsCyclotomicExtension.zeta m ℚ K)) m :=
      (IsCyclotomicExtension.zeta_spec m ℚ K).map_of_injective (algebraMap K L).injective
    let ρL := Representation.baseChange L V.ρ
    let f : Module.End L (L ⊗[K] V) := ρL s
    have hsm : s ^ m = 1 := by
      obtain ⟨d, hd⟩ := hG; rw [hd, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
    have hfm : f ^ m = 1 := by rw [← map_pow, hsm, map_one]
    have hm0 : (m : L) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    let S := (Module.End.finite_hasEigenvalue f).toFinset
    have hroot : ∀ μ ∈ S, μ ^ m = 1 := fun μ hμ ↦
      Module.End.pow_eq_one_of_hasEigenvalue hfm
        ((Module.End.finite_hasEigenvalue f).mem_toFinset.mp hμ)
    let a (μ : L) : ℕ := if h : μ ^ m = 1 then (hζL.eq_pow_of_pow_eq_one h).choose else 0
    have ha : ∀ μ ∈ S, (algebraMap K L (IsCyclotomicExtension.zeta m ℚ K)) ^ a μ = μ :=
      fun μ hμ ↦ by
        simp only [a, dite_eq_left (hroot μ hμ)]
        exact (hζL.eq_pow_of_pow_eq_one (hroot μ hμ)).choose_spec.2
    have hformula : ∀ d : ℕ, repRingEvalInt K G (s ^ d) (SplitK0.of V) =
        ∑ μ ∈ S, (Module.finrank L (f.eigenspace μ) : 𝓞 K) * ζA ^ (a μ * d) := fun d ↦ by
      apply RingOfIntegers.ext; apply (algebraMap K L).injective
      change algebraMap K L (repRingCharacter K G (SplitK0.of V) (s ^ d)) =
        algebraMap (𝓞 K) L (∑ μ ∈ S, (Module.finrank L (f.eigenspace μ) : 𝓞 K) * ζA ^ (a μ * d))
      rw [repRingCharacter_of, ← FDRep.character_ρ, ← Representation.character_baseChange]
      change LinearMap.trace L (L ⊗[K] V) (ρL (s ^ d)) = _
      rw [map_pow, Module.End.trace_pow_eq_sum_eigenvalue_pow hm0 hfm d, map_sum]
      refine Finset.sum_congr rfl fun μ hμ ↦ ?_
      rw [map_mul, map_natCast, map_pow, pow_mul,
        show algebraMap (𝓞 K) L ζA = algebraMap K L (IsCyclotomicExtension.zeta m ℚ K) from rfl,
        ha μ hμ]
    have h1 := hformula 1; rw [pow_one] at h1
    rw [h1, hformula r, map_sum, map_sum]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    simp only [map_mul, map_natCast, map_pow, mul_one, pow_mul, pow_right_comm]
    rw [show α ζA = β ζA ^ r from hζ]

/-- **Cyclotomic Galois equivariance of integral character evaluation**:
$\sigma(\mathrm{ev}_s(x)) = \mathrm{ev}_{s^{k(\sigma)}}(x)$. -/
theorem galActIntRing_repRingEvalInt (hG : Monoid.exponent G ∣ m)
    (σ : K ≃ₐ[ℚ] K) (s : G) (x : repRing K G) :
    galActIntRing K σ (repRingEvalInt K G s x) =
      repRingEvalInt K G
        (s ^ ((IsCyclotomicExtension.autEquivPow K
          (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ : ZMod m).val)) x := by
  have hζ : galActIntRing K σ (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger =
      (RingHom.id (𝓞 K)) (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger ^
        ((IsCyclotomicExtension.autEquivPow K
          (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ : ZMod m).val) := by
    apply RingOfIntegers.ext
    change σ (IsCyclotomicExtension.zeta m ℚ K) =
      algebraMap (𝓞 K) K ((IsCyclotomicExtension.zeta_spec m ℚ K).toInteger ^ _)
    rw [map_pow]
    exact IsCyclotomicExtension.autEquivPow_spec K
      (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ
  exact map_repRingEvalInt_eq_of_map_zeta hG (galActIntRing K σ).toRingHom (RingHom.id (𝓞 K))
    hζ s x

/-- Galois equivariance of extended evaluation:
$\sigma(\phi_s(\sigma^{-1}(z))) = \phi_{s^{k(\sigma)}}(z)$. -/
theorem galActIntRing_repRingTensorEval_symm (hG : Monoid.exponent G ∣ m)
    (σ : K ≃ₐ[ℚ] K) (s : G) (z : 𝓞 K ⊗[ℤ] repRing K G) :
    galActIntRing K σ (repRingTensorEval K G s (galActRepRingTensor K G σ⁻¹ z)) =
      repRingTensorEval K G
        (s ^ ((IsCyclotomicExtension.autEquivPow K
          (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ : ZMod m).val)) z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    simp only [galActRepRingTensor_tmul, repRingTensorEval_tmul, map_mul,
      galActIntRing_repRingEvalInt hG σ s x]
    congr 1; rw [← galActIntRing_symm, RingEquiv.apply_symm_apply]
  | add u v hu hv => simp [hu, hv]

/-- **Cyclotomic Galois action on prime ideals of $\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$**:
$\sigma \cdot P_{s, \mathfrak{q}} = P_{s^{k(\sigma)}, \sigma \cdot \mathfrak{q}}$. -/
theorem galActSpecRepRingTensor_repRingTensorPrime (hG : Monoid.exponent G ∣ m)
    (σ : K ≃ₐ[ℚ] K) (s : G) (q : PrimeSpectrum (𝓞 K)) :
    galActSpecRepRingTensor K G σ (repRingTensorPrime K G s q) =
      repRingTensorPrime K G
        (s ^ ((IsCyclotomicExtension.autEquivPow K
          (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ : ZMod m).val))
        (galActSpecIntRing K σ q) := by
  ext z
  simp only [mem_galActSpecRepRingTensor_iff, mem_repRingTensorPrime_iff, mem_galActSpecIntRing_iff]
  rw [← galActIntRing_repRingTensorEval_symm hG σ s z, ← galActIntRing_symm,
    RingEquiv.symm_apply_apply]

/-- **Frobenius $p$-regular congruence**: if $\mathcal{O}_K / \mathfrak{q}$ has prime
characteristic $p$, then $\mathrm{ev}_s(x) - \mathrm{ev}_{s_{p'}}(x) \in \mathfrak{q}$. -/
theorem repRingEvalInt_sub_pFreePart_mem (hG : Monoid.exponent G ∣ m)
    {q : PrimeSpectrum (𝓞 K)} {p : ℕ} [CharP (𝓞 K ⧸ q.asIdeal) p] (hp : p.Prime)
    (s : G) (x : repRing K G) :
    repRingEvalInt K G s x - repRingEvalInt K G (pFreePart p s) x ∈ q.asIdeal := by
  have : Fact p.Prime := ⟨hp⟩
  let R := 𝓞 K ⧸ q.asIdeal
  let π : 𝓞 K →+* R := Ideal.Quotient.mk q.asIdeal
  let e : ℕ := (orderOf s).factorization p
  let F : R →+* R := iterateFrobenius R p e
  have hζ : (F.comp π) (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger =
      π (IsCyclotomicExtension.zeta_spec m ℚ K).toInteger ^ (p ^ e) := rfl
  have hs_pow : s ^ (p ^ e) = pFreePart p s ^ (p ^ e) := by
    have hpe : orderOf (pPart p s) = p ^ e := orderOf_pPart p s
    calc s ^ (p ^ e) = (pFreePart p s * pPart p s) ^ (p ^ e) := by rw [pFreePart_mul_pPart]
      _ = pFreePart p s ^ (p ^ e) * pPart p s ^ (p ^ e) := (commute_pFreePart_pPart p s).mul_pow _
      _ = pFreePart p s ^ (p ^ e) := by rw [← hpe, pow_orderOf_eq_one, mul_one]
  have h1 := map_repRingEvalInt_eq_of_map_zeta hG (F.comp π) π hζ s x
  have h2 := map_repRingEvalInt_eq_of_map_zeta hG (F.comp π) π hζ (pFreePart p s) x
  have hpow :
      (π (repRingEvalInt K G s x - repRingEvalInt K G (pFreePart p s) x)) ^ (p ^ e) = 0 := by
    change F (π (repRingEvalInt K G s x - repRingEvalInt K G (pFreePart p s) x)) = 0
    rw [map_sub, map_sub]
    change (F.comp π) (repRingEvalInt K G s x) -
      (F.comp π) (repRingEvalInt K G (pFreePart p s) x) = 0
    rw [h1, h2, hs_pow, sub_self]
  have : IsDomain R := Ideal.Quotient.isDomain q.asIdeal
  exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_pow_eq_zero hpow)

/-- Over a prime $\mathfrak{q}$ of residue characteristic $p$, $P_{s_{p'}, \mathfrak{q}} =
P_{s, \mathfrak{q}}$. -/
theorem repRingTensorPrime_pFreePart_eq (hG : Monoid.exponent G ∣ m)
    {q : PrimeSpectrum (𝓞 K)} {p : ℕ} [CharP (𝓞 K ⧸ q.asIdeal) p] (hp : p.Prime) (s : G) :
    repRingTensorPrime K G (pFreePart p s) q = repRingTensorPrime K G s q :=
  le_antisymm
    (repRingTensorPrime_le_iff_forall_sub_mem.mpr ⟨le_rfl, fun x ↦ by
      simpa only [neg_sub] using q.asIdeal.neg_mem (repRingEvalInt_sub_pFreePart_mem hG hp s x)⟩)
    (repRingTensorPrime_le_iff_forall_sub_mem.mpr
      ⟨le_rfl, fun x ↦ repRingEvalInt_sub_pFreePart_mem hG hp s x⟩)

end PowerMapAndFrobenius

/-! ### Fixed subring, integrality, Galois orbit space, and maximality -/

section FixedSubringAndOrbits

variable {K : Type u} {G : Type v} [Field K] [NumberField K] [Group G]

private theorem galAct_smul_eq (σ : K ≃ₐ[ℚ] K) (z : 𝓞 K ⊗[ℤ] repRing K G) :
    σ • z = galActRepRingTensor K G σ z := by
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add u v hu hv => rw [smul_add, map_add, hu, hv]

@[instance_reducible]
private noncomputable def localGalMulSemiringAction :
    MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K ⊗[ℤ] repRing K G) :=
  { (inferInstance : DistribMulAction (K ≃ₐ[ℚ] K) (𝓞 K ⊗[ℤ] repRing K G)) with
    smul_one := fun σ ↦ by rw [galAct_smul_eq, map_one]
    smul_mul := fun σ u v ↦ by rw [galAct_smul_eq, galAct_smul_eq, galAct_smul_eq, map_mul] }

private theorem fixed_intRing_eq_intCast [IsGalois ℚ K] (a : 𝓞 K)
    (ha : ∀ σ : K ≃ₐ[ℚ] K, galActIntRing K σ a = a) : ∃ n : ℤ, a = (n : 𝓞 K) := by
  have hmem : (a : K) ∈ IntermediateField.fixedField
      (IntermediateField.fixingSubgroup (⊥ : IntermediateField ℚ K)) := by
    rw [IntermediateField.mem_fixedField_iff]
    exact fun σ _ ↦ congrArg Subtype.val (ha σ)
  rw [IsGalois.fixedField_fixingSubgroup, IntermediateField.mem_bot] at hmem
  obtain ⟨q, hq⟩ := hmem
  have hint_q : IsIntegral ℤ q := by
    have hint_a : IsIntegral ℤ (a : K) := a.2
    rw [← hq] at hint_a; exact isIntegral_algebraMap_iff.mp hint_a
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_q
  refine ⟨n, RingOfIntegers.ext ?_⟩
  change (a : K) = (n : K); rw [← hq, ← hn]
  simp only [algebraMap_int_eq, eq_intCast, map_intCast]

private theorem sum_galActRepRingTensor_mem_range [IsGalois ℚ K] [Fintype (K ≃ₐ[ℚ] K)]
    (z : 𝓞 K ⊗[ℤ] repRing K G) :
    (∑ σ : K ≃ₐ[ℚ] K, galActRepRingTensor K G σ z) ∈ Set.range (repRingToTensor K G) := by
  induction z using TensorProduct.inductionOn with
  | tmul a x =>
    have hsum : (∑ σ : K ≃ₐ[ℚ] K, galActRepRingTensor K G σ (a ⊗ₜ[ℤ] x)) =
        (∑ σ : K ≃ₐ[ℚ] K, galActIntRing K σ a) ⊗ₜ[ℤ] x := by
      rw [TensorProduct.sum_tmul]; rfl
    rw [hsum]
    obtain ⟨n, hn⟩ := fixed_intRing_eq_intCast (∑ σ : K ≃ₐ[ℚ] K, galActIntRing K σ a) fun τ ↦ by
      rw [map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ RingOfIntegers.ext rfl
    refine ⟨n • x, ?_⟩
    rw [hn]; change (1 : 𝓞 K) ⊗ₜ[ℤ] (n • x) = (n : 𝓞 K) ⊗ₜ[ℤ] x
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_one]
  | add u v hu hv =>
    obtain ⟨x₁, hx₁⟩ := hu; obtain ⟨x₂, hx₂⟩ := hv
    refine ⟨x₁ + x₂, ?_⟩
    rw [map_add, hx₁, hx₂, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun σ _ ↦ (map_add (galActRepRingTensor K G σ) u v).symm

variable [Finite G]

/-- **Fixed-subring theorem**: for any Galois number field $K/\mathbb{Q}$ and finite group $G$,
the $\mathrm{Gal}(K/\mathbb{Q})$-fixed subring of $\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$
equals the image of $R_K(G) \hookrightarrow \mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$. -/
theorem fixedPoints_galActRepRingTensor_eq_range [IsGalois ℚ K] :
    {z : 𝓞 K ⊗[ℤ] repRing K G | ∀ σ : K ≃ₐ[ℚ] K, galActRepRingTensor K G σ z = z} =
      Set.range (repRingToTensor K G) := by
  classical
  let : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  ext z; simp only [Set.mem_ofPred_eq, Set.mem_range]
  refine ⟨fun hz ↦ ?_, fun ⟨x, hx⟩ σ ↦ hx ▸ galActRepRingTensor_repRingToTensor σ x⟩
  have hN : (Fintype.card (K ≃ₐ[ℚ] K)) • z = ∑ σ : K ≃ₐ[ℚ] K, galActRepRingTensor K G σ z := by
    rw [Finset.sum_congr rfl (fun σ _ ↦ hz σ), Finset.sum_const, Finset.card_univ]
  obtain ⟨η, hη⟩ := sum_galActRepRingTensor_mem_range z
  rw [← hN] at hη
  let b := RingOfIntegers.basis K
  let : Fintype (Module.Free.ChooseBasisIndex ℤ (𝓞 K)) := Fintype.ofFinite _
  let c := fun i ↦ b.repr 1 i
  let coord := fun i ↦ TensorProduct.lift ((LinearMap.lsmul ℤ (repRing K G)).comp (b.coord i))
  have hdecomp : ∀ w : 𝓞 K ⊗[ℤ] repRing K G, w = ∑ i, b i ⊗ₜ[ℤ] coord i w := fun w ↦ by
    induction w using TensorProduct.inductionOn with
    | tmul a x =>
      have htmul : (∑ i, b i ⊗ₜ[ℤ] coord i (a ⊗ₜ[ℤ] x)) = (∑ i, (b.repr a i) • b i) ⊗ₜ[ℤ] x := by
        rw [TensorProduct.sum_tmul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change b i ⊗ₜ[ℤ] ((b.repr a i) • x) = ((b.repr a i) • b i) ⊗ₜ[ℤ] x
        rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
      rw [htmul, b.sum_repr a]
    | add u v hu hv =>
      simp_rw [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]; rw [← hu, ← hv]
  have h1_mem : (1 : ℤ) ∈ Ideal.span (Set.range c) := by
    let I : Ideal ℤ := Ideal.span (Set.range c)
    let d : ℤ := Submodule.IsPrincipal.generator I
    have hI : I = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator I).symm
    have hdvd : ∀ i, d ∣ c i := fun i ↦
      Ideal.mem_span_singleton.mp (by rw [← hI]; exact Ideal.subset_span (Set.mem_range_self i))
    choose q hq using hdvd
    let u : 𝓞 K := ∑ i, q i • b i
    have hdu : (d : 𝓞 K) * u = 1 := by
      calc (d : 𝓞 K) * u = ∑ i, (d : 𝓞 K) * (q i • b i) := Finset.mul_sum _ _ _
        _ = ∑ i, (d * q i) • b i := Finset.sum_congr rfl fun i _ ↦ by
              rw [mul_zsmul, ← zsmul_eq_mul]
        _ = ∑ i, c i • b i := Finset.sum_congr rfl fun i _ ↦ by rw [← hq i]
        _ = 1 := b.sum_repr 1
    have hd0 : d ≠ 0 := fun h0 ↦ by rw [h0, Int.cast_zero, zero_mul] at hdu; exact zero_ne_one hdu
    have hK : algebraMap ℚ K ((d : ℚ)⁻¹) = (u : K) := by
      apply mul_left_cancel₀ (show (d : K) ≠ 0 from Int.cast_ne_zero.mpr hd0)
      have hduK : (d : K) * (u : K) = 1 := by
        simpa only [map_mul, map_intCast, map_one] using congrArg (algebraMap (𝓞 K) K) hdu
      rw [hduK, ← map_intCast (algebraMap ℚ K), ← map_mul,
        mul_inv_cancel₀ (Int.cast_ne_zero.mpr hd0), map_one]
    have hint_inv : IsIntegral ℤ ((d : ℚ)⁻¹) := by
      have hint_u : IsIntegral ℤ (u : K) := u.2
      rw [← hK] at hint_u
      exact isIntegral_algebraMap_iff.mp hint_u
    obtain ⟨d', hd'⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_inv
    have hdd' : d * d' = 1 := Int.cast_injective (α := ℚ) (by
      rw [Int.cast_mul, Int.cast_one, show (d' : ℚ) = (d : ℚ)⁻¹ from hd',
        mul_inv_cancel₀ (Int.cast_ne_zero.mpr hd0)])
    change (1 : ℤ) ∈ I; rw [hI, Ideal.mem_span_singleton]; exact ⟨d', hdd'.symm⟩
  obtain ⟨r, hr⟩ := Submodule.mem_span_range_iff_exists_fun (R := ℤ).mp h1_mem
  let x : repRing K G := ∑ i, r i • coord i z
  have hcoord : ∀ i, Fintype.card (K ≃ₐ[ℚ] K) • coord i z = c i • η := fun i ↦ by
    have h1 := congrArg (coord i) hη; rw [map_nsmul] at h1; exact h1.symm
  have hNx : Fintype.card (K ≃ₐ[ℚ] K) • x = η := by
    calc Fintype.card (K ≃ₐ[ℚ] K) • x
        = ∑ i, r i • (Fintype.card (K ≃ₐ[ℚ] K) • coord i z) := by
            rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _
      _ = ∑ i, r i • (c i • η) := Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = (∑ i, r i • c i) • η := by
            rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun _ _ ↦ (smul_assoc _ _ _).symm
      _ = η := by rw [hr, one_smul]
  have hx_coord : ∀ i, coord i z = c i • x := fun i ↦ by
    have hN_eq : Fintype.card (K ≃ₐ[ℚ] K) • coord i z =
        Fintype.card (K ≃ₐ[ℚ] K) • (c i • x) := by rw [hcoord i, ← hNx, smul_comm]
    refine repRingCharacter_injective (funext fun s ↦ ?_)
    have hs := congrArg (fun u ↦ repRingCharacter K G u s) hN_eq
    rw [map_nsmul, map_nsmul, Pi.smul_apply, Pi.smul_apply, nsmul_eq_mul, nsmul_eq_mul] at hs
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hs
  refine ⟨x, ?_⟩
  rw [hdecomp z]
  calc (1 : 𝓞 K) ⊗ₜ[ℤ] x = (∑ i, c i • b i) ⊗ₜ[ℤ] x := by rw [b.sum_repr 1]
    _ = ∑ i, b i ⊗ₜ[ℤ] (c i • x) := by
          rw [TensorProduct.sum_tmul]
          exact Finset.sum_congr rfl fun _ _ ↦ by
            rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']
    _ = ∑ i, b i ⊗ₜ[ℤ] coord i z := Finset.sum_congr rfl fun i _ ↦ by rw [hx_coord i]

/-- The ring extension $R_K(G) \to+* \mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$ is integral for any
Galois number field $K/\mathbb{Q}$ and finite group $G$. -/
theorem isIntegral_repRingToTensor [IsGalois ℚ K] : (repRingToTensor K G).IsIntegral := by
  let : Algebra (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) := (repRingToTensor K G).toAlgebra
  let : MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K ⊗[ℤ] repRing K G) := localGalMulSemiringAction
  have : Algebra.IsInvariant (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) (K ≃ₐ[ℚ] K) :=
    ⟨fun z hz ↦ (Set.ext_iff.mp fixedPoints_galActRepRingTensor_eq_range z).mp
      (fun σ ↦ (galAct_smul_eq σ z).symm.trans (hz σ))⟩
  exact (Algebra.IsInvariant.isIntegral (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) (K ≃ₐ[ℚ] K)).isIntegral

/-- Contraction $\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)) \to
\mathrm{Spec}(R_K(G))$ is surjective for any Galois number field $K/\mathbb{Q}$ and finite $G$. -/
theorem comap_repRingToTensor_surjective [IsGalois ℚ K] :
    Function.Surjective (PrimeSpectrum.comap (repRingToTensor K G)) := by
  let : Algebra (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) := (repRingToTensor K G).toAlgebra
  have : Algebra.IsIntegral (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) := ⟨isIntegral_repRingToTensor⟩
  intro p
  have hbot : (⊥ : Ideal (𝓞 K ⊗[ℤ] repRing K G)).under (repRing K G) ≤ p.asIdeal := fun x hx ↦ by
    have hx0 : x = 0 :=
      (map_eq_zero_iff (repRingToTensor K G) repRingToTensor_injective).mp (Ideal.mem_bot.mp hx)
    rw [hx0]; exact p.asIdeal.zero_mem
  obtain ⟨Q, -, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral p.asIdeal ⊥ hbot
  exact ⟨⟨Q, hQprime⟩, PrimeSpectrum.ext hQunder⟩

/-- **Galois orbit theorem**: for any Galois number field $K/\mathbb{Q}$ and finite group $G$, two
prime ideals of $\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$ contract to the same prime ideal of
$R_K(G)$ if and only if they lie in the same $\mathrm{Gal}(K/\mathbb{Q})$-orbit. -/
theorem comap_repRingToTensor_eq_iff [IsGalois ℚ K]
    (P₁ P₂ : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G)) :
    PrimeSpectrum.comap (repRingToTensor K G) P₁ =
        PrimeSpectrum.comap (repRingToTensor K G) P₂ ↔
      ∃ σ : K ≃ₐ[ℚ] K, galActSpecRepRingTensor K G σ P₁ = P₂ := by
  let : Algebra (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) := (repRingToTensor K G).toAlgebra
  let : MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K ⊗[ℤ] repRing K G) := localGalMulSemiringAction
  have : SMulCommClass (K ≃ₐ[ℚ] K) (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) :=
    ⟨fun σ x z ↦ by
      change σ • (repRingToTensor K G x * z) = repRingToTensor K G x * (σ • z)
      rw [galAct_smul_eq, galAct_smul_eq, map_mul, galActRepRingTensor_repRingToTensor]⟩
  have : Algebra.IsInvariant (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) (K ≃ₐ[ℚ] K) :=
    ⟨fun z hz ↦ (Set.ext_iff.mp fixedPoints_galActRepRingTensor_eq_range z).mp
      (fun σ ↦ (galAct_smul_eq σ z).symm.trans (hz σ))⟩
  constructor
  · intro h
    obtain ⟨σ, hσ⟩ := Algebra.IsInvariant.exists_smul_of_under_eq
      (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) (K ≃ₐ[ℚ] K)
      P₁.asIdeal P₂.asIdeal (congrArg PrimeSpectrum.asIdeal h)
    refine ⟨σ, PrimeSpectrum.ext ?_⟩
    rw [hσ]; ext z; rw [mem_galActSpecRepRingTensor_iff, ← galAct_smul_eq]
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.symm
  · rintro ⟨σ, rfl⟩
    ext x
    simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, mem_galActSpecRepRingTensor_iff,
      galActRepRingTensor_repRingToTensor]

/-- For any number field $K$, $s \in G$, and nonzero prime $\mathfrak{q} \in
\mathrm{Spec}(\mathcal{O}_K)$, $P_{s, \mathfrak{q}}$ is a maximal ideal of
$\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$. -/
theorem isMaximal_repRingTensorPrime_of_ne_bot (s : G) {q : PrimeSpectrum (𝓞 K)}
    (hq : q.asIdeal ≠ ⊥) : (repRingTensorPrime K G s q).asIdeal.IsMaximal := by
  have : q.asIdeal.IsMaximal := q.isPrime.isMaximal hq
  let φ : (𝓞 K ⊗[ℤ] repRing K G) →+* (𝓞 K ⧸ q.asIdeal) :=
    (Ideal.Quotient.mk q.asIdeal).comp (repRingTensorEval K G s)
  have hsurj : Function.Surjective φ :=
    Ideal.Quotient.mk_surjective.comp (repRingTensorEval_surjective s)
  have hker : RingHom.ker φ = (repRingTensorPrime K G s q).asIdeal := by
    ext z; simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  rw [← hker]
  let : Field (𝓞 K ⧸ q.asIdeal) := Ideal.Quotient.field q.asIdeal
  exact RingHom.ker_isMaximal_of_surjective φ hsurj

private theorem ringChar_quot_eq_zero_iff (q : PrimeSpectrum (𝓞 K)) :
    ringChar (𝓞 K ⧸ q.asIdeal) = 0 ↔ q.asIdeal = ⊥ := by
  have : IsDomain (𝓞 K ⧸ q.asIdeal) := Ideal.Quotient.isDomain q.asIdeal
  constructor
  · intro h0; by_contra hne
    obtain ⟨n, hn_mem, hn_ne⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot (Ideal.IsIntegral.under_ne_bot ℤ hne)
    have hnat_mem : ((n.natAbs : ℤ) : 𝓞 K) ∈ q.asIdeal := by
      rcases Int.natAbs_eq n with h | h
      · rw [← h]; exact hn_mem
      · rw [show ((n.natAbs : ℤ) : 𝓞 K) = -((n : ℤ) : 𝓞 K) by
          exact_mod_cast (show (n.natAbs : ℤ) = -n by omega)]
        exact q.asIdeal.neg_mem hn_mem
    have hcast0 : (n.natAbs : 𝓞 K ⧸ q.asIdeal) = 0 := by
      rw [← map_natCast (Ideal.Quotient.mk q.asIdeal), Ideal.Quotient.eq_zero_iff_mem]
      simpa only [Int.cast_natCast] using hnat_mem
    have : CharP (𝓞 K ⧸ q.asIdeal) 0 := h0 ▸ ringChar.charP (𝓞 K ⧸ q.asIdeal)
    have : CharZero (𝓞 K ⧸ q.asIdeal) := CharP.charP_to_charZero (𝓞 K ⧸ q.asIdeal)
    exact Int.natAbs_ne_zero.mpr hn_ne (Nat.cast_eq_zero.mp hcast0)
  · intro hbot
    have : CharZero (𝓞 K ⧸ q.asIdeal) := ⟨fun a b hab ↦ by
      have hsub : ((a : 𝓞 K) - (b : 𝓞 K)) ∈ q.asIdeal := Ideal.Quotient.eq_zero_iff_mem.mp (by
        simpa only [map_sub, map_natCast, sub_eq_zero] using hab)
      rw [hbot, Ideal.mem_bot, sub_eq_zero] at hsub; exact Nat.cast_injective hsub⟩
    exact ringChar.eq_zero

end FixedSubringAndOrbits

/-! ### Structure theorem for `Spec(𝓞 K ⊗[ℤ] R_K(G))` and `Spec(R_K(G))` -/

section StructureTheorem

variable {K : Type u} {G : Type v} [Field K] [CharZero K] [Group G] [Finite G]
  {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K]

private theorem pow_card_eq_zero_of_forall_repRingTensorEval_eq_zero (hG : Monoid.exponent G ∣ m)
    [Fintype (K ≃ₐ[ℚ] K)] (z : 𝓞 K ⊗[ℤ] repRing K G)
    (hz : ∀ t : G, repRingTensorEval K G t z = 0) :
    z ^ Fintype.card (K ≃ₐ[ℚ] K) = 0 := by
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  let : Algebra (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) := (repRingToTensor K G).toAlgebra
  let : MulSemiringAction (K ≃ₐ[ℚ] K) (𝓞 K ⊗[ℤ] repRing K G) := localGalMulSemiringAction
  have : Algebra.IsInvariant (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) (K ≃ₐ[ℚ] K) :=
    ⟨fun w hw ↦ (Set.ext_iff.mp fixedPoints_galActRepRingTensor_eq_range w).mp
      (fun σ ↦ (galAct_smul_eq σ w).symm.trans (hw σ))⟩
  let p := MulSemiringAction.charpoly (K ≃ₐ[ℚ] K) z
  obtain ⟨qPoly, hqPoly⟩ := Algebra.IsInvariant.charpoly_mem_lifts
    (repRing K G) (𝓞 K ⊗[ℤ] repRing K G) (K ≃ₐ[ℚ] K) z
  have hq_eq : qPoly = Polynomial.X ^ Fintype.card (K ≃ₐ[ℚ] K) := by
    ext n; refine repRingEvalInt_ext_iff.mp fun t ↦ ?_
    rw [← Polynomial.coeff_map, ← Polynomial.coeff_map]
    refine congrArg (fun f : Polynomial (𝓞 K) ↦ f.coeff n) ?_
    have hmap : Polynomial.map (repRingToTensor K G) qPoly = p := hqPoly
    rw [← repRingTensorEval_comp_repRingToTensor t, ← Polynomial.map_map, hmap,
      Polynomial.map_pow, Polynomial.map_X]
    dsimp only [p, MulSemiringAction.charpoly]; rw [Polynomial.map_prod]
    have hprod : (∏ σ : K ≃ₐ[ℚ] K,
        Polynomial.map (repRingTensorEval K G t) (Polynomial.X - Polynomial.C (σ • z))) =
        ∏ _σ : K ≃ₐ[ℚ] K, (Polynomial.X : Polynomial (𝓞 K)) := by
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, galAct_smul_eq]
      have h0 : repRingTensorEval K G t (galActRepRingTensor K G σ z) = 0 := by
        have hstep := galActIntRing_repRingTensorEval_symm hG σ⁻¹ t z
        rw [inv_inv] at hstep
        exact (galActIntRing K σ⁻¹).injective (by rw [hstep, hz, map_zero])
      rw [h0, map_zero, sub_zero]
    rw [hprod, Finset.prod_const, Finset.card_univ]
  change Polynomial.map (repRingToTensor K G) qPoly = p at hqPoly
  rw [hq_eq, Polynomial.map_pow, Polynomial.map_X] at hqPoly
  have heval := MulSemiringAction.eval_charpoly (K ≃ₐ[ℚ] K) z
  dsimp only [p] at hqPoly
  rwa [← hqPoly, Polynomial.eval_pow, Polynomial.eval_X] at heval

/-- **Surjective parametrization of $\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G))$**:
every prime ideal $P$ equals $P_{s, \mathfrak{q}}$ for some $s \in G$ and
$\mathfrak{q} \in \mathrm{Spec}(\mathcal{O}_K)$. -/
theorem exists_eq_repRingTensorPrime (hG : Monoid.exponent G ∣ m)
    (P : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G)) :
    ∃ (s : G) (q : PrimeSpectrum (𝓞 K)), P = repRingTensorPrime K G s q := by
  classical
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  let : Fintype (K ≃ₐ[ℚ] K) := Fintype.ofFinite _
  let : Fintype G := Fintype.ofFinite G
  by_contra hnot; push Not at hnot
  have hnot_le : ∀ s : G, ¬ RingHom.ker (repRingTensorEval K G s) ≤ P.asIdeal := fun s hle ↦ by
    have hsurj := repRingTensorEval_surjective (K := K) (G := G) s
    let q : PrimeSpectrum (𝓞 K) :=
      ⟨Ideal.map (repRingTensorEval K G s) P.asIdeal, Ideal.map_isPrime_of_surjective hsurj hle⟩
    refine hnot s q (PrimeSpectrum.ext ?_)
    change P.asIdeal =
      Ideal.comap (repRingTensorEval K G s) (Ideal.map (repRingTensorEval K G s) P.asIdeal)
    rw [Ideal.comap_map_of_surjective' (repRingTensorEval K G s) hsurj P.asIdeal,
      sup_eq_left.mpr hle]
  choose f hf_mem hf_not_mem using fun s ↦ Set.not_subset.mp (hnot_le s)
  let z := ∏ s : G, f s
  have hz0 : ∀ t : G, repRingTensorEval K G t z = 0 := fun t ↦ by
    rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ t) (hf_mem t)
  have hz_mem : z ∈ P.asIdeal := P.isPrime.mem_of_pow_mem (Fintype.card (K ≃ₐ[ℚ] K))
    (by
      rw [pow_card_eq_zero_of_forall_repRingTensorEval_eq_zero hG z hz0]
      exact P.asIdeal.zero_mem)
  have hprod_not_mem : ∀ S : Finset G, (∏ s ∈ S, f s) ∉ P.asIdeal := fun S ↦ by
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty]
      exact fun h1 ↦ P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    | insert a S ha ih =>
      rw [Finset.prod_insert ha, P.isPrime.mul_mem_iff_mem_or_mem]; push Not
      exact ⟨hf_not_mem a, ih⟩
  exact hprod_not_mem Finset.univ hz_mem

/-- **Surjective parametrization of $\mathrm{Spec}(R_K(G))$**: every prime ideal of $R_K(G)$ has
the form $\mathfrak{p}_{s, \mathfrak{q}}$ for some $s \in G$ and
$\mathfrak{q} \in \mathrm{Spec}(\mathcal{O}_K)$. -/
theorem exists_eq_repRingPrime (hG : Monoid.exponent G ∣ m) (P : PrimeSpectrum (repRing K G)) :
    ∃ (s : G) (q : PrimeSpectrum (𝓞 K)), P = repRingPrime K G s q := by
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  obtain ⟨Q, rfl⟩ := comap_repRingToTensor_surjective P
  obtain ⟨s, q, rfl⟩ := exists_eq_repRingTensorPrime hG Q
  exact ⟨s, q, comap_repRingToTensor_repRingTensorPrime s q⟩

private theorem isConj_of_forall_repRingEvalInt_eq (hG : Monoid.exponent G ∣ m) {s t : G}
    (h : ∀ x : repRing K G, repRingEvalInt K G s x = repRingEvalInt K G t x) : IsConj s t := by
  classical
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let : Invertible (Nat.card G : L) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hspan := ClassFunction.le_span_irreducibleCharacters (k := L) (G := G)
    (ClassFunction.classIndicator (k := L) s).2
  have heq : (ClassFunction.classIndicator (k := L) s).1 s =
      (ClassFunction.classIndicator (k := L) s).1 t := by
    refine Submodule.span_induction (p := fun f _ ↦ f s = f t) ?_ rfl
      (fun _ _ _ _ h₁ h₂ ↦ by simp [h₁, h₂]) (fun _ _ _ hf ↦ by simp [hf]) hspan
    rintro f ⟨n, ρ, -, rfl⟩
    obtain ⟨x, hx, -⟩ := existsUnique_repRingCharacter_of_isPrimitiveRoot (L := L)
      (IsCyclotomicExtension.zeta_spec m ℚ K) hG (SplitK0.of (FDRep.of ρ))
    have hxval : ∀ g : G, ρ.character g = algebraMap K L (repRingCharacter K G x g) := fun g ↦ by
      simpa only [repRingCharacter_of, FDRep.character_of] using hx g
    rw [hxval s, hxval t]; exact congrArg (algebraMap K L) (congrArg Subtype.val (h x))
  rw [ClassFunction.classIndicator_apply, ClassFunction.classIndicator_apply, ite_eq_left rfl]
    at heq
  split_ifs at heq with hmk
  · exact (ConjClasses.mk_eq_mk_iff_isConj.mp hmk).symm
  · exact absurd heq one_ne_zero

private theorem isConj_pFreePart_of_forall_sub_mem (hG : Monoid.exponent G ∣ m)
    {q : PrimeSpectrum (𝓞 K)} {p : ℕ} [CharP (𝓞 K ⧸ q.asIdeal) p] (hp : p.Prime)
    {s t : G} (h : ∀ x : repRing K G, repRingEvalInt K G s x - repRingEvalInt K G t x ∈ q.asIdeal) :
    IsConj (pFreePart p s) (pFreePart p t) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let L := AlgebraicClosure K
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let s' : G := pFreePart p s
  have hs' : ¬ p ∣ orderOf s' := not_dvd_orderOf_pFreePart hp (orderOf_pos s).ne'
  let P : Sylow p (Subgroup.centralizer ({s'} : Set G)) := Classical.arbitrary _
  let : Invertible (orderOf s' : L) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr (orderOf_pos s').ne')
  let AL : Subring L := (algebraMap (𝓞 K) L).range
  have hAL : ∀ μ : L, μ ^ orderOf s' = 1 → μ ∈ AL := fun μ hμ ↦ by
    obtain ⟨k, hk⟩ := (orderOf_dvd_of_pow_eq_one (Monoid.pow_exponent_eq_one s')).trans hG
    have hμm : μ ^ m = 1 := by rw [hk, pow_mul, hμ, one_pow]
    have hζL := (IsCyclotomicExtension.zeta_spec m ℚ K).map_of_injective (algebraMap K L).injective
    obtain ⟨a, -, ha⟩ := hζL.eq_pow_of_pow_eq_one hμm
    exact ⟨(IsCyclotomicExtension.zeta_spec m ℚ K).toInteger ^ a, by rw [map_pow]; exact ha⟩
  have hmem_virt : orderOf s' • indPSectionIndicator L s' P ∈
      Submodule.span AL (virtualCharacters L G : Set (G → L)) :=
    Submodule.span_mono (ClassFunction.indVirtualCharacters_le_virtualCharacters (k := L) (G := G))
      (orderOf_nsmul_indPSectionIndicator_mem_span_indVirtualCharacters (k := L) (s := s') (P := P)
        AL hAL hs')
  have hlift : ∃ z : 𝓞 K ⊗[ℤ] repRing K G,
      ∀ y : G, algebraMap (𝓞 K) L (repRingTensorEval K G y z) =
        (orderOf s' • indPSectionIndicator L s' P) y := by
    refine Submodule.span_induction
      (p := fun f _ ↦ ∃ z : 𝓞 K ⊗[ℤ] repRing K G,
        ∀ y : G, algebraMap (𝓞 K) L (repRingTensorEval K G y z) = f y)
      ?_ ⟨0, fun _ ↦ by simp⟩
      (fun _ _ _ _ ⟨z₁, hz₁⟩ ⟨z₂, hz₂⟩ ↦ ⟨z₁ + z₂, fun g ↦ by simp [hz₁, hz₂]⟩)
      (fun ⟨_, ⟨a, rfl⟩⟩ _ _ ⟨z, hz⟩ ↦ ⟨(a ⊗ₜ[ℤ] (1 : repRing K G)) * z, fun g ↦ by
        simp only [map_mul, repRingTensorEval_tmul, map_one, mul_one, hz g]; rfl⟩)
      hmem_virt
    intro f hf
    obtain ⟨yL, hyL⟩ := mem_range_repRingCharacter_iff.mpr hf
    obtain ⟨x, hx, -⟩ := existsUnique_repRingCharacter_of_isPrimitiveRoot (L := L)
      (IsCyclotomicExtension.zeta_spec m ℚ K) hG yL
    refine ⟨(1 : 𝓞 K) ⊗ₜ[ℤ] x, fun g ↦ ?_⟩
    rw [repRingTensorEval_tmul, one_mul, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      algebraMap_repRingEvalInt_apply, ← hx g]
    exact congrFun hyL g
  obtain ⟨z, hz⟩ := hlift
  have hinj : Function.Injective (algebraMap (𝓞 K) L) := by
    rw [IsScalarTower.algebraMap_eq (𝓞 K) K L]
    exact (algebraMap K L).injective.comp Subtype.val_injective
  have hz_eq : ∀ y : G,
      repRingTensorEval K G y z = ((orderOf s' * pSectionCosetCard s' P y : ℕ) : 𝓞 K) := fun y ↦
    hinj (by rw [hz y, Pi.smul_apply, nsmul_eq_mul, indPSectionIndicator_eq_pSectionCosetCard hs',
      map_natCast, Nat.cast_mul])
  by_contra hnot
  have hzt : repRingTensorEval K G t z = 0 := by
    rw [hz_eq t, pSectionCosetCard_eq_zero_of_not_isConj (fun hts ↦ hnot hts.symm),
      mul_zero, Nat.cast_zero]
  have hdiff := repRingTensorEval_sub_mem h z
  rw [hzt, sub_zero, hz_eq s] at hdiff
  have hcast0 : ((orderOf s' * pSectionCosetCard s' P s : ℕ) : 𝓞 K ⧸ q.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk q.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hdiff
  rcases hp.dvd_mul.mp ((CharP.cast_eq_zero_iff (𝓞 K ⧸ q.asIdeal) p _).mp hcast0) with h1 | h2
  · exact hs' h1
  · exact not_dvd_pSectionCosetCard_of_isConj (IsConj.refl s') h2

/-- **Unified inclusion criterion for prime ideals of $\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$**:
$P_{s, \mathfrak{q}} \le P_{t, \mathfrak{q}'}$ if and only if $\mathfrak{q} \le \mathfrak{q}'$ and
$s_{p'} \sim_G t_{p'}$, where $p = \mathrm{char}(\mathcal{O}_K / \mathfrak{q}')$. -/
theorem repRingTensorPrime_le_iff (hG : Monoid.exponent G ∣ m)
    {s t : G} {q q' : PrimeSpectrum (𝓞 K)} :
    repRingTensorPrime K G s q ≤ repRingTensorPrime K G t q' ↔
      q ≤ q' ∧
        IsConj (pFreePart (ringChar (𝓞 K ⧸ q'.asIdeal)) s)
          (pFreePart (ringChar (𝓞 K ⧸ q'.asIdeal)) t) := by
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  have : IsDomain (𝓞 K ⧸ q'.asIdeal) := Ideal.Quotient.isDomain q'.asIdeal
  rw [repRingTensorPrime_le_iff_forall_sub_mem]
  refine and_congr_right fun _ ↦ ?_
  set p := ringChar (𝓞 K ⧸ q'.asIdeal)
  rcases CharP.char_is_prime_or_zero (𝓞 K ⧸ q'.asIdeal) p with hp | hp0
  · refine ⟨isConj_pFreePart_of_forall_sub_mem hG hp, fun hconj x ↦ ?_⟩
    have h1 := repRingEvalInt_sub_pFreePart_mem hG (q := q') hp s x
    have h2 := repRingEvalInt_sub_pFreePart_mem hG (q := q') hp t x
    have hsub : repRingEvalInt K G s x - repRingEvalInt K G t x =
        (repRingEvalInt K G s x - repRingEvalInt K G (pFreePart p s) x) -
          (repRingEvalInt K G t x - repRingEvalInt K G (pFreePart p t) x) := by
      rw [repRingEvalInt_eq_of_isConj hconj x]; ring
    rw [hsub]; exact q'.asIdeal.sub_mem h1 h2
  · have hbot : q'.asIdeal = ⊥ := (ringChar_quot_eq_zero_iff q').mp hp0
    rw [hp0, pFreePart_of_not_prime Nat.not_prime_zero, pFreePart_of_not_prime Nat.not_prime_zero]
    refine ⟨fun hsub ↦ isConj_of_forall_repRingEvalInt_eq (K := K) hG fun x ↦ ?_,
      fun hconj x ↦ by
        rw [repRingEvalInt_eq_of_isConj hconj x, sub_self]; exact q'.asIdeal.zero_mem⟩
    have hx := hsub x; rwa [hbot, Ideal.mem_bot, sub_eq_zero] at hx

/-- **Unified equality criterion for prime ideals of
$\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$**. -/
theorem repRingTensorPrime_eq_iff (hG : Monoid.exponent G ∣ m)
    {s t : G} {q q' : PrimeSpectrum (𝓞 K)} :
    repRingTensorPrime K G s q = repRingTensorPrime K G t q' ↔
      q = q' ∧
        IsConj (pFreePart (ringChar (𝓞 K ⧸ q'.asIdeal)) s)
          (pFreePart (ringChar (𝓞 K ⧸ q'.asIdeal)) t) := by
  refine ⟨fun heq ↦ ⟨le_antisymm ((repRingTensorPrime_le_iff hG).mp heq.le).1
      ((repRingTensorPrime_le_iff hG).mp heq.ge).1,
      ((repRingTensorPrime_le_iff hG).mp heq.le).2⟩, ?_⟩
  rintro ⟨rfl, hconj⟩
  exact le_antisymm ((repRingTensorPrime_le_iff hG).mpr ⟨le_rfl, hconj⟩)
    ((repRingTensorPrime_le_iff hG).mpr ⟨le_rfl, hconj.symm⟩)

/-- Minimal primes over $(0)$ are parametrized by conjugacy classes of $G$:
$P_{s, \bot} = P_{t, \bot} \iff s \sim_G t$. -/
theorem repRingTensorPrime_bot_eq_iff (hG : Monoid.exponent G ∣ m) {s t : G} :
    repRingTensorPrime K G s ⊥ = repRingTensorPrime K G t ⊥ ↔ IsConj s t := by
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  rw [repRingTensorPrime_eq_iff hG, (ringChar_quot_eq_zero_iff (K := K) ⊥).mpr rfl,
    pFreePart_of_not_prime Nat.not_prime_zero, pFreePart_of_not_prime Nat.not_prime_zero]
  simp

/-- Over a prime $\mathfrak{q}$ of residue characteristic $p$, $P_{s, \mathfrak{q}} =
P_{t, \mathfrak{q}}$ if and only if $s_{p'} \sim_G t_{p'}$. -/
theorem repRingTensorPrime_eq_iff_of_charP (hG : Monoid.exponent G ∣ m)
    {q : PrimeSpectrum (𝓞 K)} {p : ℕ} [CharP (𝓞 K ⧸ q.asIdeal) p] {s t : G} :
    repRingTensorPrime K G s q = repRingTensorPrime K G t q ↔
      IsConj (pFreePart p s) (pFreePart p t) := by
  rw [repRingTensorPrime_eq_iff hG, ringChar.eq (𝓞 K ⧸ q.asIdeal) p]; simp

/-- For every $s \in G$, $P_{s, \bot}$ is a minimal prime ideal of
$\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(G)$. -/
theorem isMin_repRingTensorPrime_bot (hG : Monoid.exponent G ∣ m) (s : G) :
    IsMin (repRingTensorPrime K G s ⊥) := by
  intro P hP
  obtain ⟨t, q, rfl⟩ := exists_eq_repRingTensorPrime hG P
  obtain ⟨hq, hconj⟩ := (repRingTensorPrime_le_iff hG).mp hP
  have hqbot : q = ⊥ := le_bot_iff.mp hq
  subst hqbot
  rw [(repRingTensorPrime_eq_iff hG).mpr ⟨rfl, hconj⟩]

/-- Equality criterion in $\mathrm{Spec}(R_K(G))$: $\mathfrak{p}_{s, \mathfrak{q}} =
\mathfrak{p}_{t, \mathfrak{q}'}$ if and only if some $\sigma \in \mathrm{Gal}(K/\mathbb{Q})$
carries $P_{s, \mathfrak{q}}$ to $P_{t, \mathfrak{q}'}$. -/
theorem repRingPrime_eq_iff (hG : Monoid.exponent G ∣ m) {s t : G} {q q' : PrimeSpectrum (𝓞 K)} :
    repRingPrime K G s q = repRingPrime K G t q' ↔
      ∃ σ : K ≃ₐ[ℚ] K,
        repRingTensorPrime K G
          (s ^ ((IsCyclotomicExtension.autEquivPow K
            (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ : ZMod m).val))
          (galActSpecIntRing K σ q) = repRingTensorPrime K G t q' := by
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  rw [← comap_repRingToTensor_repRingTensorPrime s q,
    ← comap_repRingToTensor_repRingTensorPrime t q', comap_repRingToTensor_eq_iff]
  exact exists_congr fun σ ↦ by rw [galActSpecRepRingTensor_repRingTensorPrime hG σ s q]

/-- **$\mathbb{Q}$-conjugacy criterion for minimal primes of $R_K(G)$**:
$\mathfrak{p}_{s, \bot} = \mathfrak{p}_{t, \bot}$ if and only if $s^u \sim_G t$ for some
$u \in (\mathbb{Z}/m\mathbb{Z})^\times$. -/
theorem repRingPrime_bot_eq_iff (hG : Monoid.exponent G ∣ m) {s t : G} :
    repRingPrime K G s ⊥ = repRingPrime K G t ⊥ ↔
      ∃ u : (ZMod m)ˣ, IsConj (s ^ (u : ZMod m).val) t := by
  let e := IsCyclotomicExtension.autEquivPow K
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m))
  rw [repRingPrime_eq_iff hG]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ⟨e.symm u, ?_⟩⟩
  · rw [galActSpecIntRing_bot, repRingTensorPrime_bot_eq_iff hG] at hσ; exact ⟨e σ, hσ⟩
  · rw [galActSpecIntRing_bot, repRingTensorPrime_bot_eq_iff hG]
    simpa only [e, MulEquiv.apply_symm_apply] using hu

/-- **Serre's structure theorem for $\mathrm{Spec}(R_K(G))$ and the cyclotomic Galois action.**
For any finite group $G$ and $m$-th cyclotomic extension $K/\mathbb{Q}$ with $\exp(G) \mid m$,
combines the surjective parametrization, inclusion criterion, cyclotomic Galois action formula,
fixed-subring theorem, and $\Gamma$-orbit characterization of $\mathrm{Spec}(R_K(G))$. -/
theorem spec_repRing_and_galois_action (hG : Monoid.exponent G ∣ m) :
    (∀ P : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G),
      ∃ (s : G) (q : PrimeSpectrum (𝓞 K)), P = repRingTensorPrime K G s q) ∧
    (∀ (s t : G) (q q' : PrimeSpectrum (𝓞 K)),
      repRingTensorPrime K G s q ≤ repRingTensorPrime K G t q' ↔
        q ≤ q' ∧
          IsConj (pFreePart (ringChar (𝓞 K ⧸ q'.asIdeal)) s)
            (pFreePart (ringChar (𝓞 K ⧸ q'.asIdeal)) t)) ∧
    (∀ (σ : K ≃ₐ[ℚ] K) (s : G) (q : PrimeSpectrum (𝓞 K)),
      galActSpecRepRingTensor K G σ (repRingTensorPrime K G s q) =
        repRingTensorPrime K G
          (s ^ ((IsCyclotomicExtension.autEquivPow K
            (Polynomial.cyclotomic.irreducible_rat (NeZero.pos m)) σ : ZMod m).val))
          (galActSpecIntRing K σ q)) ∧
    (Function.Injective (repRingToTensor K G) ∧
      {z : 𝓞 K ⊗[ℤ] repRing K G | ∀ σ : K ≃ₐ[ℚ] K, galActRepRingTensor K G σ z = z} =
        Set.range (repRingToTensor K G)) ∧
    (Function.Surjective (PrimeSpectrum.comap (repRingToTensor K G)) ∧
      ∀ P₁ P₂ : PrimeSpectrum (𝓞 K ⊗[ℤ] repRing K G),
        PrimeSpectrum.comap (repRingToTensor K G) P₁ =
          PrimeSpectrum.comap (repRingToTensor K G) P₂ ↔
          ∃ σ : K ≃ₐ[ℚ] K, galActSpecRepRingTensor K G σ P₁ = P₂) := by
  let : NumberField K := IsCyclotomicExtension.numberField (S := {m}) (K := ℚ) (L := K)
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  exact ⟨exists_eq_repRingTensorPrime hG,
    fun _ _ _ _ ↦ repRingTensorPrime_le_iff hG,
    galActSpecRepRingTensor_repRingTensorPrime hG,
    ⟨repRingToTensor_injective, fixedPoints_galActRepRingTensor_eq_range⟩,
    ⟨comap_repRingToTensor_surjective, comap_repRingToTensor_eq_iff⟩⟩

end StructureTheorem

/-! ### Concrete nontrivial witnesses on the cyclic group `C₃` -/

section ConcreteWitness

private theorem cyclotomicField_isCyclotomic (n : ℕ) [NeZero n] :
    IsCyclotomicExtension {n} ℚ (CyclotomicField n ℚ) := by
  have h : CyclotomicField.algebra n ℚ = DivisionRing.toRatAlgebra :=
    Algebra.algebra_ext _ _ (RingHom.congr_fun
      (Subsingleton.elim (α := ℚ →+* CyclotomicField n ℚ) _ _))
  exact h ▸ CyclotomicField.isCyclotomicExtension n ℚ

private theorem exponent_multiplicative_zmod_three_dvd :
    Monoid.exponent (Multiplicative (ZMod 3)) ∣ 3 :=
  Monoid.exponent_dvd_of_forall_pow_eq_one (by decide)

private theorem orderOf_zmod_three_gen :
    orderOf (Multiplicative.ofAdd (1 : ZMod 3)) = 3 :=
  orderOf_eq_prime (by decide) (by decide)

private theorem exists_prime_intRing_charP {K : Type u} [Field K] [NumberField K]
    {p : ℕ} (hp : p.Prime) :
    ∃ q : PrimeSpectrum (𝓞 K), CharP (𝓞 K ⧸ q.asIdeal) p := by
  have hPprime : (Ideal.span {(p : ℤ)}).IsPrime := by
    rw [Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)]
    exact Nat.prime_iff_prime_int.mp hp
  have hbot : (⊥ : Ideal (𝓞 K)).under ℤ ≤ Ideal.span {(p : ℤ)} := fun z hz ↦ by
    have hz0 : z = 0 := Int.cast_injective (α := 𝓞 K) (by simpa using Ideal.mem_bot.mp hz)
    rw [hz0]; exact Ideal.zero_mem _
  obtain ⟨Q, -, hQprime, hQunder⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral (Ideal.span {(p : ℤ)}) (⊥ : Ideal (𝓞 K)) hbot
  refine ⟨⟨Q, hQprime⟩, ⟨fun n ↦ ?_⟩⟩
  rw [← map_natCast (Ideal.Quotient.mk Q), Ideal.Quotient.eq_zero_iff_mem]
  have hmem : (n : 𝓞 K) ∈ Q ↔ (n : ℤ) ∈ Q.under ℤ := by
    rw [Ideal.mem_under]; simp only [algebraMap_int_eq, map_natCast]
  rw [hmem, hQunder, Ideal.mem_span_singleton, Int.natCast_dvd_natCast]

/-- On $C_3 = \mathrm{Multiplicative}(\mathbb{Z}/3\mathbb{Z})$ over $K = \mathbb{Q}(\zeta_3)$,
the minimal primes $P_{1, \bot}, P_{g, \bot}, P_{g^2, \bot}$ of
$\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(C_3)$ are pairwise distinct. -/
theorem repRingTensorPrime_zmod_three_pairwise_ne :
    repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) 1 ⊥ ≠
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ ∧
    repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) 1 ⊥ ≠
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥ ∧
    repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ ≠
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥ := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := cyclotomicField_isCyclotomic 3
  have hG := exponent_multiplicative_zmod_three_dvd
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [ne_eq, repRingTensorPrime_bot_eq_iff (m := 3) hG, isConj_iff_eq] <;> decide

/-- On $C_3$ over $K = \mathbb{Q}(\zeta_3)$, the unique nontrivial automorphism $\sigma \ne 1$ in
$\mathrm{Gal}(K/\mathbb{Q})$ acts nontrivially on
$\mathrm{Spec}(\mathcal{O}_K \otimes_{\mathbb{Z}} R_K(C_3))$ by swapping $P_{g, \bot}$ and
$P_{g^2, \bot}$. -/
theorem galActSpecRepRingTensor_zmod_three_nontrivial :
    ∃ σ : CyclotomicField 3 ℚ ≃ₐ[ℚ] CyclotomicField 3 ℚ,
      σ ≠ 1 ∧
      galActSpecRepRingTensor (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) σ
        (repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3)) ⊥) =
        repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥ ∧
      galActSpecRepRingTensor (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) σ
        (repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥) =
        repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ ∧
      galActSpecRepRingTensor (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) σ
        (repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3)) ⊥) ≠
        repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := cyclotomicField_isCyclotomic 3
  have hG := exponent_multiplicative_zmod_three_dvd
  let e := IsCyclotomicExtension.autEquivPow (CyclotomicField 3 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 3))
  let u : (ZMod 3)ˣ := Units.mkOfMulEqOne 2 2 (by decide)
  have hu : (e (e.symm u) : ZMod 3).val = 2 := by rw [MulEquiv.apply_symm_apply]; rfl
  have hne : e.symm u ≠ 1 := fun h ↦ by
    have h1 : u = 1 := by simpa only [MulEquiv.apply_symm_apply, map_one] using congrArg e h
    exact absurd h1 (by decide)
  have hact : galActSpecRepRingTensor (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) (e.symm u)
      (repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)) ⊥) =
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥ := by
    rw [galActSpecRepRingTensor_repRingTensorPrime (m := 3) hG, galActSpecIntRing_bot]
    exact congrArg (fun k ↦ repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
      (Multiplicative.ofAdd (1 : ZMod 3) ^ k) ⊥) hu
  have hact2 : galActSpecRepRingTensor (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) (e.symm u)
      (repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥) =
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ := by
    rw [galActSpecRepRingTensor_repRingTensorPrime (m := 3) hG, galActSpecIntRing_bot, hu]
    exact congrArg (fun x ↦ repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) x ⊥)
      (by decide : (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ^ 2 = Multiplicative.ofAdd (1 : ZMod 3))
  exact ⟨e.symm u, hne, hact, hact2, hact ▸ repRingTensorPrime_zmod_three_pairwise_ne.2.2.symm⟩

/-- In $\mathrm{Spec}(R_K(C_3))$ over $K = \mathbb{Q}(\zeta_3)$, the $\Gamma$-orbit collapses
$\mathfrak{p}_{g, \bot} = \mathfrak{p}_{g^2, \bot}$ while keeping
$\mathfrak{p}_{1, \bot} \ne \mathfrak{p}_{g, \bot}$. -/
theorem repRingPrime_zmod_three_orbit_collapse :
    repRingPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ =
      repRingPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3) ^ 2) ⊥ ∧
    repRingPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) 1 ⊥ ≠
      repRingPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
        (Multiplicative.ofAdd (1 : ZMod 3)) ⊥ := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := cyclotomicField_isCyclotomic 3
  have hG := exponent_multiplicative_zmod_three_dvd
  refine ⟨?_, ?_⟩
  · rw [repRingPrime_bot_eq_iff (m := 3) hG]
    exact ⟨Units.mkOfMulEqOne 2 2 (by decide), IsConj.refl _⟩
  · rw [ne_eq, repRingPrime_bot_eq_iff (m := 3) hG]
    rintro ⟨u, hu⟩; rw [one_pow, isConj_iff_eq] at hu; exact absurd hu (by decide)

/-- Over $K = \mathbb{Q}(\zeta_3)$ and $C_3$, characteristic-$3$ primes collapse
$P_{1, \mathfrak{q}_3} = P_{g, \mathfrak{q}_3}$ while characteristic-$2$ primes separate
$P_{1, \mathfrak{q}_2} \ne P_{g, \mathfrak{q}_2}$. -/
theorem exists_prime_zmod_three_collapse_and_separation :
    (∃ q₃ : PrimeSpectrum (𝓞 (CyclotomicField 3 ℚ)),
      CharP (𝓞 (CyclotomicField 3 ℚ) ⧸ q₃.asIdeal) 3 ∧
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) 1 q₃ =
        repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3)) q₃) ∧
    (∃ q₂ : PrimeSpectrum (𝓞 (CyclotomicField 3 ℚ)),
      CharP (𝓞 (CyclotomicField 3 ℚ) ⧸ q₂.asIdeal) 2 ∧
      repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3)) 1 q₂ ≠
        repRingTensorPrime (CyclotomicField 3 ℚ) (Multiplicative (ZMod 3))
          (Multiplicative.ofAdd (1 : ZMod 3)) q₂) := by
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) := cyclotomicField_isCyclotomic 3
  have hG := exponent_multiplicative_zmod_three_dvd
  have hord := orderOf_zmod_three_gen
  constructor
  · obtain ⟨q₃, hq₃⟩ :=
      exists_prime_intRing_charP (K := CyclotomicField 3 ℚ) (by decide : Nat.Prime 3)
    refine ⟨q₃, hq₃, ?_⟩
    rw [repRingTensorPrime_eq_iff_of_charP (m := 3) hG (p := 3), pFreePart_one]
    have hg3 : pFreePart 3 (Multiplicative.ofAdd (1 : ZMod 3)) = 1 :=
      orderOf_eq_one_iff.mp (by
        rw [orderOf_pFreePart, hord, Nat.Prime.factorization_self (by decide)]; norm_num)
    rw [hg3]; exact IsConj.refl 1
  · obtain ⟨q₂, hq₂⟩ :=
      exists_prime_intRing_charP (K := CyclotomicField 3 ℚ) (by decide : Nat.Prime 2)
    refine ⟨q₂, hq₂, ?_⟩
    rw [ne_eq, repRingTensorPrime_eq_iff_of_charP (m := 3) hG (p := 2), pFreePart_one,
      isConj_iff_eq]
    have hpart : pPart 2 (Multiplicative.ofAdd (1 : ZMod 3)) = 1 :=
      orderOf_eq_one_iff.mp (by
        rw [orderOf_pPart, hord, Nat.factorization_eq_zero_of_not_dvd (by decide)]; norm_num)
    have hg2 : pFreePart 2 (Multiplicative.ofAdd (1 : ZMod 3)) =
        Multiplicative.ofAdd (1 : ZMod 3) := by
      simpa only [hpart, mul_one] using pFreePart_mul_pPart 2 (Multiplicative.ofAdd (1 : ZMod 3))
    rw [hg2]; decide

end ConcreteWitness

end TauCeti
