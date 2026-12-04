module

public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Topology

import Mathlib.RingTheory.Int.Basic

/-!
# Goldman Ideals, Goldman Domains, and Locally Closed Spectral Points

This module develops the theory of Goldman ideals and Goldman domains (following Goldman and
Kaplansky) and connects them to the Zariski topology of `PrimeSpectrum R` and to Jacobson rings:

1. **Strict superprime intersection, Goldman ideals, and Goldman domains**: for any ideal `P` of a
   commutative semiring `R`, `P.strictSuperprimeInf` is the infimum of all prime ideals strictly
   containing `P`, and `P.IsGoldman` expresses that `P` is prime and strictly contained in
   `P.strictSuperprimeInf` (equivalently, some `u ∉ P` belongs to every prime ideal `Q > P`). Over
   a commutative ring `R`, `Ring.IsGoldmanDomain R` expresses that `R` is an integral domain whose
   zero ideal `⊥` is Goldman.
2. **Permanence properties**: compatibility of `strictSuperprimeInf` and `IsGoldman` along
   surjective ring homomorphisms, quotients (`P.IsGoldman ↔ Ring.IsGoldmanDomain (R ⧸ P)`), ring
   isomorphisms, and coordinate prime ideals of binary product semirings `R × S`.
3. **Zariski locally closed singletons and Kaplansky's localization theorem**: on `PrimeSpectrum R`,
   a singleton `{x}` is locally closed if and only if `{y | x < y}` is Zariski closed, if and only
   if `x.asIdeal` is Goldman (`PrimeSpectrum.isGoldman_tfae`). Over an integral domain `R`, `R` is
   a Goldman domain if and only if some nonzero principal localization `Localization.Away u` is a
   field (`Ring.isGoldmanDomain_tfae`).
4. **Radical intersection and Kaplansky's Jacobson criterion**: every radical ideal is the infimum
   of the Goldman ideals containing it (`Ideal.sInf_isGoldman_eq_radical`), and a commutative ring
   is a Jacobson ring if and only if every Goldman ideal is maximal
   (`isJacobsonRing_iff_forall_isGoldman_isMaximal`).
5. **Domain-authentic `[Nontrivial]` witnesses**: `Localization.AtPrime (Ideal.span {(2 : ℤ)})` is a
   Goldman domain that is not a field (yielding a non-maximal Goldman ideal), whereas `ℤ` is an
   integral domain that is not a Goldman domain (yielding a non-locally-closed generic point in
   `PrimeSpectrum ℤ`).

## Main declarations

* `Ideal.strictSuperprimeInf`, `Ideal.mem_strictSuperprimeInf_iff`,
  `Ideal.strictSuperprimeInf_eq_top_iff`, `Ideal.strictSuperprimeInf_le_jacobson`.
* `Ideal.IsGoldman`, `Ideal.isGoldman_iff`, `Ideal.isGoldman_iff_exists_notMem`,
  `Ideal.IsMaximal.isGoldman`, `Ideal.IsGoldman.witness`.
* `Ring.IsGoldmanDomain`, `Ring.isGoldmanDomain_iff`, `Ring.isGoldmanDomain_of_isField`,
  `Field.isGoldmanDomain`.
* `Ideal.comap_strictSuperprimeInf_of_surjective`, `Ideal.isGoldman_comap_iff_of_surjective`,
  `Ideal.isGoldman_iff_isGoldmanDomain_quotient`, `RingEquiv.comap_strictSuperprimeInf`,
  `RingEquiv.isGoldman_comap_iff`, `RingEquiv.isGoldmanDomain_iff`,
  `Ideal.strictSuperprimeInf_prod_top`, `Ideal.strictSuperprimeInf_top_prod`,
  `Ideal.isGoldman_prod_top_iff`, `Ideal.isGoldman_top_prod_iff`.
* `PrimeSpectrum.vanishingIdeal_strictSuperprimes`, `PrimeSpectrum.closure_strictSuperprimes`,
  `PrimeSpectrum.isLocallyClosed_singleton_iff_isGoldman`,
  `PrimeSpectrum.isClosed_strictSuperprimes_iff_isGoldman`, `PrimeSpectrum.isGoldman_tfae`,
  `Ring.isGoldmanDomain_tfae`, `Ring.isGoldmanDomain_iff_exists_isField_away`.
* `Ideal.exists_le_isGoldman_of_notMem_radical`, `Ideal.sInf_isGoldman_eq_radical`,
  `IsJacobsonRing.isMaximal_of_isGoldman`,
  `IsJacobsonRing.strictSuperprimeInf_eq_of_isPrime_of_not_isMaximal`,
  `isJacobsonRing_iff_forall_isGoldman_isMaximal`.
* `Int.instIsMaximalSpanTwo`, `Int.isGoldmanDomain_localization_span_two`,
  `Int.not_isField_localization_span_two`, `Int.not_isMaximal_bot_localization_span_two`,
  `Int.strictSuperprimeInf_bot`, `Int.not_isGoldman_bot`, `Int.not_isGoldmanDomain`,
  `PrimeSpectrum.not_isLocallyClosed_singleton_bot_int`,
  `exists_nontrivial_isGoldman_not_isMaximal`, `exists_nontrivial_isPrime_not_isGoldman`,
  `exists_isGoldmanDomain_not_isField`, `exists_isDomain_not_isGoldmanDomain`.
-/

@[expose] public section

open scoped Topology

/-! ### 1. Strict Superprime Intersection, Goldman Ideals, and Goldman Domains -/

namespace Ideal

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- The *strict superprime intersection* $\bigcap_{\mathfrak{q} \in \mathrm{Spec}(R),\, P \subsetneq
\mathfrak{q}} \mathfrak{q}$ of an ideal $P$ of a commutative semiring $R$ (equal to $\top$ when no
prime ideal strictly contains $P$). -/
def strictSuperprimeInf (P : Ideal R) : Ideal R :=
  sInf {Q : Ideal R | Q.IsPrime ∧ P < Q}

/-- Definitional unfolding of `Ideal.strictSuperprimeInf`. -/
theorem strictSuperprimeInf_def (P : Ideal R) :
    P.strictSuperprimeInf = sInf {Q : Ideal R | Q.IsPrime ∧ P < Q} := rfl

/-- Membership characterization of `Ideal.strictSuperprimeInf`: $x$ belongs to
`P.strictSuperprimeInf` if and only if $x$ belongs to every prime ideal $Q$ strictly containing
$P$. -/
@[simp, grind =] theorem mem_strictSuperprimeInf_iff {P : Ideal R} {x : R} :
    x ∈ P.strictSuperprimeInf ↔ ∀ Q : Ideal R, Q.IsPrime → P < Q → x ∈ Q := by
  simp only [strictSuperprimeInf_def, Submodule.mem_sInf, Set.mem_ofPred_eq, and_imp]

/-- Every ideal $P$ is contained in its strict superprime intersection `P.strictSuperprimeInf`. -/
theorem le_strictSuperprimeInf (P : Ideal R) : P ≤ P.strictSuperprimeInf :=
  le_sInf fun _ ⟨_, hPQ⟩ ↦ hPQ.le

/-- Any prime ideal $Q$ strictly containing $P$ contains `P.strictSuperprimeInf`. -/
theorem strictSuperprimeInf_le {P Q : Ideal R} (hQ : Q.IsPrime) (hPQ : P < Q) :
    P.strictSuperprimeInf ≤ Q := sInf_le ⟨hQ, hPQ⟩

/-- `P.strictSuperprimeInf = ⊤` if and only if no prime ideal strictly contains $P$. -/
@[simp, grind =] theorem strictSuperprimeInf_eq_top_iff {P : Ideal R} :
    P.strictSuperprimeInf = ⊤ ↔ ∀ Q : Ideal R, Q.IsPrime → ¬ P < Q :=
  ⟨fun h Q hQ hPQ ↦ hQ.ne_top (top_unique (h ▸ strictSuperprimeInf_le (Q := Q) hQ hPQ)),
   fun h ↦ eq_top_iff.mpr fun _ _ ↦ mem_strictSuperprimeInf_iff.mpr fun Q hQ hPQ ↦
     (h Q hQ hPQ).elim⟩

/-- For any maximal ideal $M$ of a commutative semiring $R$, `M.strictSuperprimeInf = ⊤` since no
proper ideal strictly contains $M$. -/
theorem IsMaximal.strictSuperprimeInf_eq_top {M : Ideal R} (hM : M.IsMaximal) :
    M.strictSuperprimeInf = ⊤ :=
  strictSuperprimeInf_eq_top_iff.mpr fun Q hQ hMQ ↦ hQ.ne_top (hM.1.2 Q hMQ)

/-- A *Goldman ideal* (or *G-ideal*) of a commutative semiring $R$ is a prime ideal $P$ that is
strictly contained in the intersection of all prime ideals strictly containing $P$. -/
def IsGoldman (P : Ideal R) : Prop :=
  P.IsPrime ∧ P < P.strictSuperprimeInf

/-- Definitional unfolding of `Ideal.IsGoldman`. -/
theorem isGoldman_def (P : Ideal R) : P.IsGoldman = (P.IsPrime ∧ P < P.strictSuperprimeInf) := rfl

/-- Unfolding equivalence for `Ideal.IsGoldman`: $P$ is Goldman if and only if $P$ is prime and
strictly contained in `P.strictSuperprimeInf`. -/
@[simp, grind =] theorem isGoldman_iff {P : Ideal R} :
    P.IsGoldman ↔ P.IsPrime ∧ P < P.strictSuperprimeInf := Iff.rfl

/-- Every Goldman ideal is prime. -/
theorem IsGoldman.isPrime {P : Ideal R} (hP : P.IsGoldman) : P.IsPrime := hP.1

/-- Every Goldman ideal is strictly contained in its strict superprime intersection. -/
theorem IsGoldman.lt_strictSuperprimeInf {P : Ideal R} (hP : P.IsGoldman) :
    P < P.strictSuperprimeInf := hP.2

/-- Every Goldman ideal is distinct from its strict superprime intersection. -/
theorem IsGoldman.ne_strictSuperprimeInf {P : Ideal R} (hP : P.IsGoldman) :
    P ≠ P.strictSuperprimeInf := hP.2.ne

/-- A prime ideal $P$ is a Goldman ideal if and only if $P \ne P.\mathrm{strictSuperprimeInf}$. -/
theorem isGoldman_iff_ne_strictSuperprimeInf {P : Ideal R} (hP : P.IsPrime) :
    P.IsGoldman ↔ P ≠ P.strictSuperprimeInf :=
  ⟨IsGoldman.ne_strictSuperprimeInf, fun hne ↦ ⟨hP, lt_of_le_of_ne P.le_strictSuperprimeInf hne⟩⟩

/-- Elementwise characterization of Goldman ideals: an ideal $P$ of $R$ is Goldman if and only if
$P$ is prime and there exists $u \notin P$ lying in every prime ideal strictly containing $P$. -/
theorem isGoldman_iff_exists_notMem {P : Ideal R} :
    P.IsGoldman ↔ P.IsPrime ∧ ∃ u ∉ P, ∀ Q : Ideal R, Q.IsPrime → P < Q → u ∈ Q := by
  refine and_congr_right fun _ ↦ ?_
  rw [lt_iff_le_not_ge, and_iff_right P.le_strictSuperprimeInf, IsConcreteLE.not_le_iff_exists]
  exact ⟨fun ⟨u, huS, huP⟩ ↦ ⟨u, huP, mem_strictSuperprimeInf_iff.mp huS⟩,
    fun ⟨u, huP, huQ⟩ ↦ ⟨u, mem_strictSuperprimeInf_iff.mpr huQ, huP⟩⟩

/-- Every maximal ideal of a commutative semiring $R$ is a Goldman ideal. -/
theorem IsMaximal.isGoldman {M : Ideal R} (hM : M.IsMaximal) : M.IsGoldman :=
  ⟨hM.isPrime, hM.strictSuperprimeInf_eq_top.symm ▸ lt_top_iff_ne_top.mpr hM.ne_top⟩

/-- Chosen separating witness $u \in R \setminus P$ of a Goldman ideal $P$, belonging to every prime
ideal strictly containing $P$. -/
noncomputable def IsGoldman.witness {P : Ideal R} (hP : P.IsGoldman) : R :=
  (isGoldman_iff_exists_notMem.mp hP).2.choose

/-- The witness `hP.witness` of a Goldman ideal $P$ does not belong to $P$. -/
theorem IsGoldman.witness_notMem {P : Ideal R} (hP : P.IsGoldman) : hP.witness ∉ P :=
  (isGoldman_iff_exists_notMem.mp hP).2.choose_spec.1

/-- The witness `hP.witness` of a Goldman ideal $P$ belongs to every prime ideal $Q > P$. -/
theorem IsGoldman.witness_mem_of_lt {P Q : Ideal R} (hP : P.IsGoldman) (hQ : Q.IsPrime)
    (hPQ : P < Q) : hP.witness ∈ Q :=
  (isGoldman_iff_exists_notMem.mp hP).2.choose_spec.2 Q hQ hPQ

/-- The witness `hP.witness` of a Goldman ideal $P$ belongs to `P.strictSuperprimeInf`. -/
theorem IsGoldman.witness_mem_strictSuperprimeInf {P : Ideal R} (hP : P.IsGoldman) :
    hP.witness ∈ P.strictSuperprimeInf :=
  mem_strictSuperprimeInf_iff.mpr fun _ hQ hPQ ↦ hP.witness_mem_of_lt hQ hPQ

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- For any non-maximal ideal $P$ of a commutative ring $R$, every maximal ideal containing $P$
strictly contains $P$, so `P.strictSuperprimeInf ≤ P.jacobson`. -/
theorem strictSuperprimeInf_le_jacobson {P : Ideal R} (hP : ¬ P.IsMaximal) :
    P.strictSuperprimeInf ≤ P.jacobson :=
  le_sInf fun _ ⟨hPM, hM⟩ ↦
    strictSuperprimeInf_le hM.isPrime (lt_of_le_of_ne hPM fun hEq ↦ hP (hEq ▸ hM))

end CommRing

end Ideal

namespace Ring

/-- A commutative ring $R$ is a *Goldman domain* (or *G-domain*) if $R$ is an integral domain whose
zero ideal $\bot$ is a Goldman ideal. -/
def IsGoldmanDomain (R : Type*) [CommRing R] : Prop :=
  IsDomain R ∧ (⊥ : Ideal R).IsGoldman

/-- Definitional unfolding of `Ring.IsGoldmanDomain`. -/
theorem isGoldmanDomain_def (R : Type*) [CommRing R] :
    IsGoldmanDomain R = (IsDomain R ∧ (⊥ : Ideal R).IsGoldman) := rfl

/-- Unfolding equivalence for `Ring.IsGoldmanDomain`: $R$ is a Goldman domain if and only if $R$
is an integral domain and the zero ideal $\bot$ is Goldman. -/
@[simp, grind =] theorem isGoldmanDomain_iff {R : Type*} [CommRing R] :
    IsGoldmanDomain R ↔ IsDomain R ∧ (⊥ : Ideal R).IsGoldman := Iff.rfl

/-- Every Goldman domain is an integral domain. -/
theorem IsGoldmanDomain.isDomain {R : Type*} [CommRing R] (hR : Ring.IsGoldmanDomain R) :
    IsDomain R := hR.1

/-- In a Goldman domain $R$, the zero ideal $\bot$ is a Goldman ideal. -/
theorem IsGoldmanDomain.isGoldman_bot {R : Type*} [CommRing R] (hR : Ring.IsGoldmanDomain R) :
    (⊥ : Ideal R).IsGoldman := hR.2

/-- Every commutative ring satisfying `IsField R` is a Goldman domain. -/
theorem isGoldmanDomain_of_isField {R : Type*} [CommRing R] (hR : IsField R) :
    IsGoldmanDomain R := by
  let _ : Field R := hR.toField
  exact ⟨inferInstance, Ideal.bot_isMaximal.isGoldman⟩

end Ring

/-- Every field $K$ is a Goldman domain. -/
theorem Field.isGoldmanDomain (K : Type*) [Field K] : Ring.IsGoldmanDomain K :=
  Ring.isGoldmanDomain_of_isField (Field.toIsField K)

/-! ### 2. Permanence Along Surjections, Quotients, Equivalences, and Products -/

namespace Ideal

section SurjectiveCommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Along any surjective ring homomorphism $f : R \to S$ of commutative rings, preimage commutes
with `Ideal.strictSuperprimeInf`. -/
theorem comap_strictSuperprimeInf_of_surjective {f : R →+* S} (hf : Function.Surjective f)
    (P : Ideal S) : P.strictSuperprimeInf.comap f = (P.comap f).strictSuperprimeInf := by
  ext x
  simp only [Ideal.mem_comap, mem_strictSuperprimeInf_iff]
  refine ⟨fun h Q hQ hPQ ↦ ?_, fun h Q' hQ' hPQ' ↦ ?_⟩
  · have hker : RingHom.ker f ≤ Q :=
      (RingHom.ker_eq_comap_bot f).trans_le ((Ideal.comap_mono bot_le).trans hPQ.le)
    have hQmap_prime : (Q.map f).IsPrime := Q.map_isPrime_of_surjective hf hker
    have hQcomap : (Q.map f).comap f = Q := by
      rw [Ideal.comap_map_of_surjective f hf, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hker]
    have hlt : P < Q.map f := by
      refine lt_of_le_of_ne ?_ fun hEq ↦ hPQ.ne (hQcomap ▸ congrArg (Ideal.comap f) hEq)
      rw [← Ideal.map_comap_of_surjective f hf P]
      exact Ideal.map_mono hPQ.le
    have hfx : f x ∈ Q.map f := h (Q.map f) hQmap_prime hlt
    exact hQcomap ▸ Ideal.mem_comap.mpr hfx
  · have hQ'_prime : (Q'.comap f).IsPrime := hQ'.comap f
    have hlt : P.comap f < Q'.comap f :=
      lt_of_le_of_ne (Ideal.comap_mono hPQ'.le) fun hEq ↦
        hPQ'.ne (Ideal.comap_injective_of_surjective f hf hEq)
    exact Ideal.mem_comap.mp (h (Q'.comap f) hQ'_prime hlt)

/-- Along a surjective ring homomorphism $f : R \to S$ of commutative rings, an ideal $P$ of $S$ is
Goldman if and only if its preimage $P.\mathrm{comap}\, f$ is Goldman in $R$. -/
theorem isGoldman_comap_iff_of_surjective {f : R →+* S} (hf : Function.Surjective f)
    {P : Ideal S} : (P.comap f).IsGoldman ↔ P.IsGoldman := by
  simp only [isGoldman_iff, ← comap_strictSuperprimeInf_of_surjective hf]
  refine and_congr ?_ ?_
  · refine ⟨fun hP ↦ ?_, fun hP ↦ hP.comap f⟩
    have hker : RingHom.ker f ≤ P.comap f :=
      (RingHom.ker_eq_comap_bot f).trans_le (Ideal.comap_mono bot_le)
    have hmap : ((P.comap f).map f).IsPrime := (P.comap f).map_isPrime_of_surjective hf hker
    rwa [Ideal.map_comap_of_surjective f hf P] at hmap
  · exact ⟨fun hlt ↦ lt_of_le_of_ne P.le_strictSuperprimeInf
      fun hEq ↦ hlt.ne (congrArg (Ideal.comap f) hEq),
      fun hlt ↦ lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun hEq ↦
        hlt.ne (Ideal.comap_injective_of_surjective f hf hEq)⟩

/-- An ideal $P$ of a commutative ring $R$ is a Goldman ideal if and only if the quotient ring
$R / P$ is a Goldman domain. -/
theorem isGoldman_iff_isGoldmanDomain_quotient {P : Ideal R} :
    P.IsGoldman ↔ Ring.IsGoldmanDomain (R ⧸ P) := by
  have hcomap : (⊥ : Ideal (R ⧸ P)).comap (Ideal.Quotient.mk P) = P := by
    rw [← RingHom.ker_eq_comap_bot, Ideal.mk_ker]
  rw [Ring.isGoldmanDomain_iff, Ideal.Quotient.isDomain_iff_prime,
    ← isGoldman_comap_iff_of_surjective Ideal.Quotient.mk_surjective, hcomap]
  exact ⟨fun hP ↦ ⟨hP.isPrime, hP⟩, fun ⟨_, hP⟩ ↦ hP⟩

end SurjectiveCommRing

end Ideal

namespace RingEquiv

section CommSemiring

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- A ring isomorphism $e : R \simeq+* S$ of commutative semirings commutes with
`Ideal.strictSuperprimeInf` under `Ideal.comap`. -/
theorem comap_strictSuperprimeInf (e : R ≃+* S) (P : Ideal S) :
    P.strictSuperprimeInf.comap e.toRingHom = (P.comap e.toRingHom).strictSuperprimeInf := by
  ext x
  simp only [Ideal.mem_comap, Ideal.mem_strictSuperprimeInf_iff]
  refine ⟨fun h Q hQ hPQ ↦ ?_, fun h Q' hQ' hPQ' ↦ ?_⟩
  · have hQ' : (Q.comap e.symm.toRingHom).IsPrime := hQ.comap e.symm.toRingHom
    have hQeq : (Q.comap e.symm.toRingHom).comap e.toRingHom = Q := by
      simp only [Ideal.comap_comap, RingEquiv.symm_toRingHom_comp_toRingHom, Ideal.comap_id]
    have hlt : P < Q.comap e.symm.toRingHom := by
      refine lt_of_le_of_ne ?_ fun hEq ↦ hPQ.ne (hQeq ▸ congrArg (Ideal.comap e.toRingHom) hEq)
      intro y hy
      simpa only [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingEquiv.apply_symm_apply] using
        hPQ.le (Ideal.mem_comap.mpr (by simpa using hy))
    have hfx : e.symm (e x) ∈ Q := h _ hQ' hlt
    rwa [RingEquiv.symm_apply_apply] at hfx
  · have hQ : (Q'.comap e.toRingHom).IsPrime := hQ'.comap e.toRingHom
    have hlt : P.comap e.toRingHom < Q'.comap e.toRingHom :=
      lt_of_le_of_ne (Ideal.comap_mono hPQ'.le) fun hEq ↦
        hPQ'.ne (Ideal.comap_injective_of_surjective e.toRingHom e.surjective hEq)
    exact h (Q'.comap e.toRingHom) hQ hlt

/-- Contraction along a ring isomorphism $e : R \simeq+* S$ of commutative semirings preserves and
reflects Goldman ideals. -/
theorem isGoldman_comap_iff (e : R ≃+* S) {P : Ideal S} :
    (P.comap e.toRingHom).IsGoldman ↔ P.IsGoldman := by
  simp only [Ideal.isGoldman_iff, ← e.comap_strictSuperprimeInf]
  refine and_congr ?_ ?_
  · refine ⟨fun hP ↦ ?_, fun hP ↦ hP.comap e.toRingHom⟩
    have hP' : ((P.comap e.toRingHom).comap e.symm.toRingHom).IsPrime := hP.comap e.symm.toRingHom
    simpa only [Ideal.comap_comap, RingEquiv.toRingHom_comp_symm_toRingHom, Ideal.comap_id]
      using hP'
  · exact ⟨fun hlt ↦ lt_of_le_of_ne P.le_strictSuperprimeInf
      fun hEq ↦ hlt.ne (congrArg (Ideal.comap e.toRingHom) hEq),
      fun hlt ↦ lt_of_le_of_ne (Ideal.comap_mono hlt.le) fun hEq ↦
        hlt.ne (Ideal.comap_injective_of_surjective e.toRingHom e.surjective hEq)⟩

end CommSemiring

section CommRing

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Being a Goldman domain is invariant under ring isomorphism $e : R \simeq+* S$. -/
theorem isGoldmanDomain_iff (e : R ≃+* S) :
    Ring.IsGoldmanDomain R ↔ Ring.IsGoldmanDomain S := by
  have hbot : (⊥ : Ideal S).comap e.toRingHom = ⊥ :=
    Ideal.comap_bot_of_injective e.toRingHom e.injective
  rw [Ring.isGoldmanDomain_iff, Ring.isGoldmanDomain_iff, ← e.isGoldman_comap_iff, hbot]
  exact and_congr_left fun _ ↦ ⟨fun _ ↦ e.symm.toMulEquiv.isDomain R,
    fun _ ↦ e.toMulEquiv.isDomain S⟩

end CommRing

end RingEquiv

namespace Ideal

section Prod

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- In a binary product $R \times S$ of commutative semirings, the strict superprime intersection of
$P \times \top$ is $P.\mathrm{strictSuperprimeInf} \times \top$. -/
theorem strictSuperprimeInf_prod_top (P : Ideal R) :
    (P.prod (⊤ : Ideal S)).strictSuperprimeInf = P.strictSuperprimeInf.prod (⊤ : Ideal S) := by
  ext ⟨r, s⟩
  simp only [mem_prod, Submodule.mem_top, and_true, mem_strictSuperprimeInf_iff]
  refine ⟨fun h q hq hPq ↦ ?_, fun h Q hQ hPQ ↦ ?_⟩
  · have hQprime : (q.prod (⊤ : Ideal S)).IsPrime :=
      let _ := hq; Ideal.isPrime_ideal_prod_top
    have hlt : P.prod (⊤ : Ideal S) < q.prod (⊤ : Ideal S) :=
      lt_of_le_of_ne (Ideal.prod_mono_left hPq.le) fun hEq ↦ hPq.ne (Ideal.prod_inj.mp hEq).1
    exact (h _ hQprime hlt).1
  · rcases (Ideal.ideal_prod_prime Q).mp hQ with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · have hPq : P < q := lt_of_le_of_ne
        (by simpa only [map_fst_prod] using Ideal.map_mono (f := RingHom.fst R S) hPQ.le)
        fun hEq ↦ hPQ.ne (hEq ▸ rfl)
      exact ⟨h q hq hPq, Submodule.mem_top⟩
    · have htop : (⊤ : Ideal S) ≤ q := by
        simpa only [map_snd_prod] using Ideal.map_mono (f := RingHom.snd R S) hPQ.le
      exact (hq.ne_top (top_unique htop)).elim

/-- In a binary product $R \times S$ of commutative semirings, the strict superprime intersection of
$\top \times Q$ is $\top \times Q.\mathrm{strictSuperprimeInf}$. -/
theorem strictSuperprimeInf_top_prod (Q : Ideal S) :
    ((⊤ : Ideal R).prod Q).strictSuperprimeInf = (⊤ : Ideal R).prod Q.strictSuperprimeInf := by
  have hcomm : (⊤ : Ideal R).prod Q =
      (Q.prod (⊤ : Ideal R)).comap (RingEquiv.prodComm (R := R) (S := S)).toRingHom := by
    ext ⟨r, s⟩; simp [and_comm]
  rw [hcomm, ← (RingEquiv.prodComm (R := R) (S := S)).comap_strictSuperprimeInf,
    strictSuperprimeInf_prod_top]
  ext ⟨r, s⟩; simp [and_comm]

/-- In a product $R \times S$ of commutative semirings, $P \times \top$ is a Goldman ideal if and
only if $P$ is a Goldman ideal of $R$. -/
theorem isGoldman_prod_top_iff {P : Ideal R} :
    (P.prod (⊤ : Ideal S)).IsGoldman ↔ P.IsGoldman := by
  rw [isGoldman_iff, isGoldman_iff, strictSuperprimeInf_prod_top]
  refine and_congr ⟨Ideal.isPrime_of_isPrime_prod_top, fun hP ↦
    let _ := hP; Ideal.isPrime_ideal_prod_top⟩ ?_
  exact ⟨fun hlt ↦ lt_of_le_of_ne
      (by simpa only [map_fst_prod] using Ideal.map_mono (f := RingHom.fst R S) hlt.le)
      fun hEq ↦ hlt.ne (hEq ▸ rfl),
    fun hlt ↦ lt_of_le_of_ne (Ideal.prod_mono_left hlt.le) fun hEq ↦
      hlt.ne (Ideal.prod_inj.mp hEq).1⟩

/-- In a product $R \times S$ of commutative semirings, $\top \times Q$ is a Goldman ideal if and
only if $Q$ is a Goldman ideal of $S$. -/
theorem isGoldman_top_prod_iff {Q : Ideal S} :
    ((⊤ : Ideal R).prod Q).IsGoldman ↔ Q.IsGoldman := by
  have hcomm : (⊤ : Ideal R).prod Q =
      (Q.prod (⊤ : Ideal R)).comap (RingEquiv.prodComm (R := R) (S := S)).toRingHom := by
    ext ⟨r, s⟩; simp [and_comm]
  rw [hcomm, (RingEquiv.prodComm (R := R) (S := S)).isGoldman_comap_iff, isGoldman_prod_top_iff]

end Prod

end Ideal

/-! ### 3. Zariski Locally Closed Points and Kaplansky's Localization Criterion -/

namespace PrimeSpectrum

section LocallyClosed

variable {R : Type*} [CommSemiring R]

/-- For any point $x \in \mathrm{Spec}(R)$, the vanishing ideal of the strict specialization locus
$\{y \in \mathrm{Spec}(R) \mid x < y\}$ is `x.asIdeal.strictSuperprimeInf`. -/
theorem vanishingIdeal_strictSuperprimes (x : PrimeSpectrum R) :
    vanishingIdeal {y : PrimeSpectrum R | x < y} = x.asIdeal.strictSuperprimeInf := by
  ext r
  rw [mem_vanishingIdeal, Ideal.mem_strictSuperprimeInf_iff]
  exact ⟨fun h Q hQ hPQ ↦ h ⟨Q, hQ⟩ hPQ, fun h y hxy ↦ h y.asIdeal y.isPrime hxy⟩

/-- For any point $x \in \mathrm{Spec}(R)$, the Zariski closure of the strict specialization locus
$\{y \in \mathrm{Spec}(R) \mid x < y\}$ is `zeroLocus x.asIdeal.strictSuperprimeInf`. -/
theorem closure_strictSuperprimes (x : PrimeSpectrum R) :
    closure {y : PrimeSpectrum R | x < y} = zeroLocus (x.asIdeal.strictSuperprimeInf : Set R) := by
  rw [← zeroLocus_vanishingIdeal_eq_closure, vanishingIdeal_strictSuperprimes]

/-- On `PrimeSpectrum R`, the strict specialization locus $\{y \mid x < y\}$ is Zariski closed if
and only if `x.asIdeal` is a Goldman ideal. -/
theorem isClosed_strictSuperprimes_iff_isGoldman {x : PrimeSpectrum R} :
    IsClosed {y : PrimeSpectrum R | x < y} ↔ x.asIdeal.IsGoldman := by
  rw [← closure_subset_iff_isClosed, closure_strictSuperprimes, Ideal.isGoldman_iff]
  refine ⟨fun hsub ↦ ⟨x.isPrime, lt_of_le_of_ne x.asIdeal.le_strictSuperprimeInf fun hEq ↦ ?_⟩,
    fun ⟨_, hlt⟩ y hy ↦ ?_⟩
  · have hxmem : x ∈ zeroLocus (x.asIdeal.strictSuperprimeInf : Set R) := by
      rw [mem_zeroLocus, SetLike.coe_subset_coe, ← hEq]
    exact lt_irrefl x (hsub hxmem)
  · rw [mem_zeroLocus, SetLike.coe_subset_coe] at hy
    change x.asIdeal < y.asIdeal
    exact lt_of_le_of_ne (x.asIdeal.le_strictSuperprimeInf.trans hy) fun hEq ↦
      hlt.not_ge (hy.trans hEq.symm.le)

/-- A singleton `{x}` in `PrimeSpectrum R` is locally closed in the Zariski topology if and only if
`x.asIdeal` is a Goldman ideal. -/
@[simp, grind =] theorem isLocallyClosed_singleton_iff_isGoldman {x : PrimeSpectrum R} :
    IsLocallyClosed ({x} : Set (PrimeSpectrum R)) ↔ x.asIdeal.IsGoldman := by
  have hsdiff : closure ({x} : Set (PrimeSpectrum R)) \ {x} = {y : PrimeSpectrum R | x < y} := by
    ext y
    simp only [Set.mem_sdiff, ← le_iff_mem_closure, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      lt_iff_le_and_ne, ne_eq, eq_comm]
  rw [isLocallyClosed_iff_isOpen_coborder, coborder, isOpen_compl_iff,
    hsdiff, isClosed_strictSuperprimes_iff_isGoldman]

/-- **Four-way characterization of Goldman points in `PrimeSpectrum R`**: for $x \in
\mathrm{Spec}(R)$, `x.asIdeal.IsGoldman`, `IsLocallyClosed {x}`,
`IsClosed {y : PrimeSpectrum R | x < y}`, and existence of $f \notin x.\mathrm{asIdeal}$ isolating
$x$ inside $V(x.\mathrm{asIdeal})$ via $V(x.\mathrm{asIdeal}) \cap D(f) = \{x\}$ are equivalent. -/
theorem isGoldman_tfae (x : PrimeSpectrum R) :
    List.TFAE
      [x.asIdeal.IsGoldman,
       IsLocallyClosed ({x} : Set (PrimeSpectrum R)),
       IsClosed {y : PrimeSpectrum R | x < y},
       ∃ f ∉ x.asIdeal,
         zeroLocus (x.asIdeal : Set R) ∩ (basicOpen f : Set (PrimeSpectrum R)) = {x}] := by
  tfae_have 2 ↔ 1 := isLocallyClosed_singleton_iff_isGoldman
  tfae_have 3 ↔ 1 := isClosed_strictSuperprimes_iff_isGoldman
  tfae_have 1 → 4 := fun hG ↦ by
    refine ⟨hG.witness, hG.witness_notMem, Set.Subset.antisymm (fun y ⟨hyZ, hyD⟩ ↦ ?_) ?_⟩
    · rw [Set.mem_singleton_iff]
      by_contra hne
      have hxy : x < y := lt_of_le_of_ne hyZ (Ne.symm hne)
      exact hyD (hG.witness_mem_of_lt y.isPrime hxy)
    · rw [Set.singleton_subset_iff]
      exact ⟨Set.Subset.rfl, hG.witness_notMem⟩
  tfae_have 4 → 2 := fun ⟨f, _, hEq⟩ ↦
    ⟨(basicOpen f : Set (PrimeSpectrum R)), zeroLocus (x.asIdeal : Set R), isOpen_basicOpen,
      isClosed_zeroLocus _, hEq.symm.trans (Set.inter_comm _ _)⟩
  tfae_finish

end LocallyClosed

end PrimeSpectrum

namespace Ring

section KaplanskyLocalization

variable {R : Type*} [CommRing R] [IsDomain R]

variable (R) in
/-- **Kaplansky's Theorem on Goldman Domains**: for an integral domain $R$, the following four
conditions are equivalent:
1. $R$ is a Goldman domain (`Ring.IsGoldmanDomain R`);
2. the zero ideal $\bot \subseteq R$ is a Goldman ideal (`(⊥ : Ideal R).IsGoldman`);
3. there exists $u \ne 0$ in $R$ belonging to every nonzero prime ideal of $R$;
4. there exists $u \ne 0$ in $R$ whose principal localization `Localization.Away u` is a field. -/
theorem isGoldmanDomain_tfae :
    List.TFAE
      [IsGoldmanDomain R,
       (⊥ : Ideal R).IsGoldman,
       ∃ u : R, u ≠ 0 ∧ ∀ Q : Ideal R, Q.IsPrime → Q ≠ ⊥ → u ∈ Q,
       ∃ u : R, u ≠ 0 ∧ IsField (Localization.Away u)] := by
  tfae_have 1 ↔ 2 := by rw [isGoldmanDomain_iff, and_iff_right ‹IsDomain R›]
  tfae_have 2 ↔ 3 := by
    rw [Ideal.isGoldman_iff_exists_notMem, and_iff_right Ideal.isPrime_bot]
    simp only [Ideal.mem_bot, bot_lt_iff_ne_bot]
  tfae_have 3 → 4 := fun ⟨u, hu, hQ⟩ ↦ by
    refine ⟨u, hu, ?_⟩
    have : IsDomain (Localization.Away u) := Localization.Away.isDomain hu
    by_contra hnf
    obtain ⟨p, hp0, hp⟩ := Ring.not_isField_iff_exists_prime.mp hnf
    let _ := hp
    obtain ⟨hp_under, hdisj⟩ :=
      (IsLocalization.isPrime_iff_isPrime_disjoint (.powers u) (Localization.Away u) p).mp hp
    have hbot_lt : ⊥ < p.under R :=
      IsLocalization.bot_lt_under_prime (.powers u) (Localization.Away u)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hu) p hp0
    exact Set.disjoint_left.mp hdisj (Submonoid.mem_powers u) (hQ (p.under R) hp_under hbot_lt.ne')
  tfae_have 4 → 3 := fun ⟨u, hu, hf⟩ ↦ by
    refine ⟨u, hu, fun Q hQ hQ0 ↦ by_contra fun huQ ↦ ?_⟩
    have hdisj : Disjoint (Submonoid.powers u : Set R) Q :=
      (Q.disjoint_powers_iff_notMem u hQ.isRadical).mpr huQ
    let p : Ideal (Localization.Away u) := Q.map (algebraMap R (Localization.Away u))
    have hp : p.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint (.powers u) (Localization.Away u) Q hQ hdisj
    have hunder : p.under R = Q :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers u) (Localization.Away u) hQ hdisj
    have hinj : Function.Injective (algebraMap R (Localization.Away u)) :=
      IsLocalization.injective (Localization.Away u)
        (powers_le_nonZeroDivisors_of_noZeroDivisors hu)
    have hp0 : p ≠ ⊥ := fun hp_bot ↦ hQ0 <| by
      rw [← hunder, hp_bot]
      exact Ideal.comap_bot_of_injective _ hinj
    let _ : Field (Localization.Away u) := hf.toField
    exact Ring.not_isField_iff_exists_prime.mpr ⟨p, hp0, hp⟩ hf
  tfae_finish

/-- An integral domain $R$ is a Goldman domain if and only if there exists $u \ne 0$ in $R$ such
that `Localization.Away u` is a field. -/
theorem isGoldmanDomain_iff_exists_isField_away :
    IsGoldmanDomain R ↔ ∃ u : R, u ≠ 0 ∧ IsField (Localization.Away u) :=
  (isGoldmanDomain_tfae R).out 1 4

end KaplanskyLocalization

end Ring

/-! ### 4. Radical Intersection by Goldman Ideals and Kaplansky's Jacobson Criterion -/

namespace Ideal

section KrullGoldman

variable {R : Type*} [CommSemiring R]

/-- **Krull–Goldman separation**: for any ideal $I$ of a commutative semiring $R$ and any element
$x \notin \sqrt{I}$, there exists a Goldman ideal $P \supseteq I$ with $x \notin P$ (obtained as an
ideal maximal among those containing $I$ and disjoint from $\{1, x, x^2, \dots\}$). -/
theorem exists_le_isGoldman_of_notMem_radical {I : Ideal R} {x : R} (hx : x ∉ I.radical) :
    ∃ P : Ideal R, I ≤ P ∧ P.IsGoldman ∧ x ∉ P := by
  have hdisjI : Disjoint (I : Set R) (Submonoid.powers x) := by
    rw [Set.disjoint_right]
    rintro _ ⟨n, rfl⟩ hyI
    exact hx ⟨n, hyI⟩
  obtain ⟨P, hIP, hPmax⟩ :=
    zorn_le_nonempty₀ {K : Ideal R | Disjoint (K : Set R) (Submonoid.powers x)}
      (fun c hc hchain K₀ hK₀ ↦
        ⟨sSup c, Set.disjoint_left.mpr fun y hyS hyM ↦ by
          obtain ⟨J, hJc, hyJ⟩ :=
            (Submodule.mem_sSup_of_directed ⟨K₀, hK₀⟩ hchain.directedOn).mp hyS
          exact Set.disjoint_left.mp (hc hJc) hyJ hyM, fun _ ↦ le_sSup⟩)
      I hdisjI
  have hPprime : P.IsPrime :=
    isPrime_of_maximally_disjoint P (Submonoid.powers x) hPmax.prop
      fun _ hPJ ↦ hPmax.not_prop_of_gt hPJ
  have hxP : x ∉ P := fun hxP ↦
    Set.disjoint_left.mp hPmax.prop hxP (Submonoid.mem_powers x)
  refine ⟨P, hIP, isGoldman_iff_exists_notMem.mpr ⟨hPprime, x, hxP, fun Q hQ hPQ ↦ ?_⟩, hxP⟩
  have hndisj : ¬ Disjoint (Q : Set R) (Submonoid.powers x) := hPmax.not_prop_of_gt hPQ
  rw [Set.not_disjoint_iff] at hndisj
  obtain ⟨y, hyQ, ⟨n, rfl⟩⟩ := hndisj
  exact hQ.mem_of_pow_mem n hyQ

/-- Every radical ideal $I.\mathrm{radical}$ of a commutative semiring $R$ is the infimum of all
Goldman ideals containing $I$. -/
theorem sInf_isGoldman_eq_radical (I : Ideal R) :
    sInf {P : Ideal R | I ≤ P ∧ P.IsGoldman} = I.radical := by
  refine le_antisymm (fun x hx ↦ by_contra fun hxrad ↦ ?_)
    (le_sInf fun P ⟨hIP, hPG⟩ ↦ hPG.isPrime.radical_le_iff.mpr hIP)
  obtain ⟨P, hIP, hPG, hxP⟩ := exists_le_isGoldman_of_notMem_radical hxrad
  exact hxP (Submodule.mem_sInf.mp hx P ⟨hIP, hPG⟩)

end KrullGoldman

end Ideal

section JacobsonCriterion

variable {R : Type*} [CommRing R]

/-- In a Jacobson ring $R$, every Goldman ideal is maximal. -/
theorem IsJacobsonRing.isMaximal_of_isGoldman [hR : IsJacobsonRing R] {P : Ideal R}
    (hP : P.IsGoldman) : P.IsMaximal := by
  by_contra hnotMax
  have hle : P.strictSuperprimeInf ≤ P :=
    (P.strictSuperprimeInf_le_jacobson hnotMax).trans (hR.out hP.isPrime.isRadical).le
  exact hP.lt_strictSuperprimeInf.not_ge hle

/-- In a Jacobson ring $R$, every non-maximal prime ideal equals the intersection of all prime
ideals strictly containing it (`P.strictSuperprimeInf = P`). -/
theorem IsJacobsonRing.strictSuperprimeInf_eq_of_isPrime_of_not_isMaximal [hR : IsJacobsonRing R]
    {P : Ideal R} (hP : P.IsPrime) (hM : ¬ P.IsMaximal) : P.strictSuperprimeInf = P :=
  le_antisymm ((P.strictSuperprimeInf_le_jacobson hM).trans (hR.out hP.isRadical).le)
    P.le_strictSuperprimeInf

/-- **Kaplansky's Jacobson Criterion**: a commutative ring $R$ is a Jacobson ring if and only if
every Goldman ideal of $R$ is maximal. -/
theorem isJacobsonRing_iff_forall_isGoldman_isMaximal :
    IsJacobsonRing R ↔ ∀ P : Ideal R, P.IsGoldman → P.IsMaximal := by
  refine ⟨fun _ _ hP ↦ IsJacobsonRing.isMaximal_of_isGoldman hP, fun h ↦ ?_⟩
  refine isJacobsonRing_iff.mpr fun I hI ↦ ?_
  have hset : {P : Ideal R | I ≤ P ∧ P.IsMaximal} = {P : Ideal R | I ≤ P ∧ P.IsGoldman} :=
    Set.ext fun P ↦ and_congr_right fun _ ↦ ⟨Ideal.IsMaximal.isGoldman, h P⟩
  rw [Ideal.jacobson, hset, Ideal.sInf_isGoldman_eq_radical, hI.radical]

end JacobsonCriterion

/-! ### 5. Domain-Authentic `[Nontrivial]` Positive and Negative Witnesses -/

section Witnesses

namespace Int

/-- The principal ideal `(2)` of `ℤ` is maximal (hence prime). -/
instance instIsMaximalSpanTwo : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible

end Int

/-- Non-field Goldman domain witness: the discrete valuation ring
`Localization.AtPrime (Ideal.span {(2 : ℤ)})` is a Goldman domain (since its nonzero element `2`
belongs to its unique nonzero prime ideal). -/
theorem Int.isGoldmanDomain_localization_span_two :
    Ring.IsGoldmanDomain (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  refine ((Ring.isGoldmanDomain_tfae S).out 1 3 rfl rfl).mpr
    ⟨algebraMap ℤ S 2, ?_, fun Q hQ hQ0 ↦ ?_⟩
  · intro h0
    have h20 : (2 : ℤ) = 0 :=
      (injective_iff_map_eq_zero' (algebraMap ℤ S)).mp
        (FaithfulSMul.algebraMap_injective ℤ S) 2 |>.mp h0
    omega
  · let _ := hQ
    have hbot_lt : ⊥ < Q.under ℤ :=
      IsLocalization.bot_lt_under_prime (Ideal.span {(2 : ℤ)}).primeCompl S
        (Ideal.span {(2 : ℤ)}).primeCompl_le_nonZeroDivisors Q hQ0
    have hQle : Q ≤ IsLocalRing.maximalIdeal S := IsLocalRing.le_maximalIdeal hQ.ne_top
    have hunder_le : Q.under ℤ ≤ Ideal.span {(2 : ℤ)} :=
      (Ideal.comap_mono hQle).trans Localization.AtPrime.under_maximalIdeal.le
    have hQunder_prime : (Q.under ℤ).IsPrime := hQ.comap (algebraMap ℤ S)
    obtain ⟨p, hp, hpEq⟩ :=
      (Ideal.isPrime_iff_of_isPrincipalIdealRing hbot_lt.ne').mp hQunder_prime
    have hdvd : (2 : ℤ) ∣ p :=
      Ideal.span_singleton_le_span_singleton.mp (hpEq ▸ hunder_le)
    have hassoc : Associated (2 : ℤ) p :=
      (Int.prime_two.dvd_prime_iff_associated hp).mp hdvd
    have hspan : Q.under ℤ = Ideal.span {(2 : ℤ)} :=
      hpEq.trans (Ideal.span_singleton_eq_span_singleton.mpr hassoc.symm)
    have h2mem : (2 : ℤ) ∈ Q.under ℤ := hspan.symm ▸ Ideal.mem_span_singleton_self 2
    exact Ideal.mem_comap.mp h2mem

/-- `Localization.AtPrime (Ideal.span {(2 : ℤ)})` is not a field, since `2` is a nonzero nonunit in
its maximal ideal. -/
theorem Int.not_isField_localization_span_two :
    ¬ IsField (Localization.AtPrime (Ideal.span {(2 : ℤ)})) := by
  let S := Localization.AtPrime (Ideal.span {(2 : ℤ)})
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  intro hmax_bot
  have h2mem : algebraMap ℤ S 2 ∈ IsLocalRing.maximalIdeal S :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff S (Ideal.span {(2 : ℤ)}) 2).mpr
      (Ideal.mem_span_singleton_self 2)
  rw [hmax_bot, Ideal.mem_bot] at h2mem
  have h20 : (2 : ℤ) = 0 :=
    (injective_iff_map_eq_zero' (algebraMap ℤ S)).mp
      (FaithfulSMul.algebraMap_injective ℤ S) 2 |>.mp h2mem
  omega

/-- In `Localization.AtPrime (Ideal.span {(2 : ℤ)})`, the zero ideal `⊥` is not maximal (even though
it is a Goldman ideal). -/
theorem Int.not_isMaximal_bot_localization_span_two :
    ¬ (⊥ : Ideal (Localization.AtPrime (Ideal.span {(2 : ℤ)}))).IsMaximal := by
  intro hmax
  apply Int.not_isField_localization_span_two
  rw [IsLocalRing.isField_iff_maximalIdeal_eq]
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

/-- Over `ℤ`, the intersection of all nonzero prime ideals is `(⊥ : Ideal ℤ)`. -/
theorem Int.strictSuperprimeInf_bot : (⊥ : Ideal ℤ).strictSuperprimeInf = ⊥ := by
  refine eq_bot_iff.mpr fun x hx ↦ ?_
  rw [Ideal.mem_bot]
  by_contra hx0
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp_prime
  have hQprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp_int.ne_zero).mpr hp_int
  have hbot_lt : (⊥ : Ideal ℤ) < Ideal.span {(p : ℤ)} := by
    rw [bot_lt_iff_ne_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact hp_int.ne_zero
  have hxp : x ∈ Ideal.span {(p : ℤ)} :=
    Ideal.mem_strictSuperprimeInf_iff.mp hx _ hQprime hbot_lt
  have hdvd : p ∣ x.natAbs := Int.natCast_dvd.mp (Ideal.mem_span_singleton.mp hxp)
  have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hx0) hdvd
  omega

/-- The generic prime ideal `(⊥ : Ideal ℤ)` is not a Goldman ideal. -/
theorem Int.not_isGoldman_bot : ¬ (⊥ : Ideal ℤ).IsGoldman :=
  fun h ↦ h.ne_strictSuperprimeInf Int.strictSuperprimeInf_bot.symm

/-- `ℤ` is an integral domain that is not a Goldman domain. -/
theorem Int.not_isGoldmanDomain : ¬ Ring.IsGoldmanDomain ℤ :=
  fun h ↦ Int.not_isGoldman_bot h.isGoldman_bot

/-- In `PrimeSpectrum ℤ`, the generic point singleton `{⊥}` is not locally closed. -/
theorem PrimeSpectrum.not_isLocallyClosed_singleton_bot_int :
    ¬ IsLocallyClosed ({(⊥ : PrimeSpectrum ℤ)} : Set (PrimeSpectrum ℤ)) :=
  mt PrimeSpectrum.isLocallyClosed_singleton_iff_isGoldman.mp Int.not_isGoldman_bot

/-- Non-vacuity and separation witness: there exists a nontrivial commutative ring carrying a
Goldman ideal that is not maximal. -/
theorem exists_nontrivial_isGoldman_not_isMaximal :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (P : Ideal R), P.IsGoldman ∧ ¬ P.IsMaximal :=
  ⟨Localization.AtPrime (Ideal.span {(2 : ℤ)}), inferInstance, inferInstance, ⊥,
    Int.isGoldmanDomain_localization_span_two.isGoldman_bot,
    Int.not_isMaximal_bot_localization_span_two⟩

/-- Non-tautology witness: there exists a nontrivial commutative ring carrying a prime ideal that is
not a Goldman ideal. -/
theorem exists_nontrivial_isPrime_not_isGoldman :
    ∃ (R : Type) (_ : CommRing R) (_ : Nontrivial R) (P : Ideal R), P.IsPrime ∧ ¬ P.IsGoldman :=
  ⟨ℤ, inferInstance, inferInstance, ⊥, Ideal.isPrime_bot, Int.not_isGoldman_bot⟩

/-- Non-vacuity and separation witness: there exists a Goldman domain that is not a field. -/
theorem exists_isGoldmanDomain_not_isField :
    ∃ (R : Type) (_ : CommRing R), Ring.IsGoldmanDomain R ∧ ¬ IsField R :=
  ⟨Localization.AtPrime (Ideal.span {(2 : ℤ)}), inferInstance,
    Int.isGoldmanDomain_localization_span_two, Int.not_isField_localization_span_two⟩

/-- Non-tautology witness: there exists an integral domain that is not a Goldman domain. -/
theorem exists_isDomain_not_isGoldmanDomain :
    ∃ (R : Type) (_ : CommRing R), IsDomain R ∧ ¬ Ring.IsGoldmanDomain R :=
  ⟨ℤ, inferInstance, inferInstance, Int.not_isGoldmanDomain⟩

end Witnesses
