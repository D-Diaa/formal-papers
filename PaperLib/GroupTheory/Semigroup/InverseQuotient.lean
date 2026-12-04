module

public import PaperLib.GroupTheory.Semigroup.InverseStructure

/-!
# Inverse Semigroup Quotients, Natural Order, $F$-Inverse Monoids, and Exel's Monoid

This module develops quotient inverse semigroups, the natural partial order and compatibility
theory for inverse semigroups, $F$-inverse semigroups and monoids, and Exel's monoid (the
Birget–Rhodes prefix expansion of a group):

1. **Quotient inverse semigroups (`Con.instInverseSemigroupQuotient`)**: every multiplicative
   congruence `c : Con S` on an inverse semigroup $S$ equips `c.Quotient` with a canonical
   `InverseSemigroup` structure whose involution lifts `star`, whose idempotents are precisely the
   images of idempotents of $S$, and whose projection preserves the natural partial order
   `InverseSemigroup.NaturalLE`.
2. **Natural partial order, compatibility, and idempotent-pure congruences**:
   `InverseSemigroup.naturalPartialOrder`, the greatest lower bound $e f$ of idempotents
   $e, f \in E(S)$, the natural-order characterization of the minimum group congruence $\sigma$
   ($s \mathrel{\sigma} t \iff \exists u,\; u \le s \land u \le t$), the characterization of
   idempotent-pure congruences by containment in the compatibility relation
   (`InverseSemigroup.isIdempotentPure_iff_le_areCompatible`) and hence containment in $\sigma$,
   the characterization of groups among nonempty inverse semigroups by triviality of the natural
   partial order (`InverseSemigroup.isGroup_iff_naturalLE_eq`,
   `InverseSemigroup.groupOfTrivialNaturalLE`), and the canonical inverse semigroup structure on a
   group (`InverseSemigroup.ofGroup`).
3. **$F$-inverse semigroups (`InverseSemigroup.IsFInverse`)**: inverse semigroups in which every
   $\sigma$-class has a greatest element under `NaturalLE` (`IsFInverse.sigmaMax`), with uniqueness,
   $\sigma$-invariance, star-commutation, automatic $E$-unitarity (`IsFInverse.isEUnitary`),
   idempotent-purity of $\sigma$, and existence of a multiplicative identity when nonempty
   (`IsFInverse.exists_one`).
4. **Exel's monoid / Birget–Rhodes prefix expansion (`InverseSemigroup.ExelMonoid G`)**: for any
   group $G$, the inverse monoid of pairs $(A, g)$ with $A \subseteq G$ finite and $1, g \in A$,
   complete API for its idempotents, natural partial order, minimum group congruence, $F$-inverse
   property with $\sigma$-maximum `ExelMonoid.of x.val`, canonical group isomorphism
   `ExelMonoid.maxGroupQuotientMulEquiv : MaxGroupQuotient (ExelMonoid G) ≃* G`, and concrete
   `[Nontrivial]` positive and negative witnesses for `IsFInverse`.

## Main declarations

- `Con.instStarQuotient`, `Con.instInvolutiveStarQuotient`, `Con.instStarMulQuotient`,
  `Con.instInverseSemigroupQuotient`, `Con.coe_star`, `Con.mkMulHom_star`,
  `Con.mem_idempotents_quotient_iff`, `Con.naturalLE_mk_of_naturalLE`.
- `InverseSemigroup.naturalPartialOrder`, `InverseSemigroup.isGLB_pair_of_mem_idempotents`,
  `InverseSemigroup.minGroupCon_iff_exists_naturalLE`,
  `InverseSemigroup.isIdempotentPure_iff_le_areCompatible`,
  `InverseSemigroup.areCompatible_imp_minGroupCon`,
  `InverseSemigroup.le_minGroupCon_of_isIdempotentPure`,
  `InverseSemigroup.areCompatible_of_naturalLE`,
  `InverseSemigroup.naturalLE_eq_iff_unique_idempotent`,
  `InverseSemigroup.isGroup_iff_naturalLE_eq`, `InverseSemigroup.groupOfTrivialNaturalLE`,
  `InverseSemigroup.ofGroup`, `InverseSemigroup.mem_idempotents_ofGroup_iff`,
  `InverseSemigroup.naturalLE_ofGroup_iff`.
- `InverseSemigroup.IsFInverse`, `InverseSemigroup.IsFInverse.sigmaMax`,
  `InverseSemigroup.IsFInverse.sigmaMax_rel`, `InverseSemigroup.IsFInverse.naturalLE_sigmaMax`,
  `InverseSemigroup.IsFInverse.sigmaMax_unique`,
  `InverseSemigroup.IsFInverse.sigmaMax_eq_of_minGroupCon`,
  `InverseSemigroup.IsFInverse.sigmaMax_star`, `InverseSemigroup.IsFInverse.isEUnitary`,
  `InverseSemigroup.IsFInverse.isIdempotentPure_minGroupCon`,
  `InverseSemigroup.IsFInverse.exists_one`.
- `InverseSemigroup.ExelMonoid`, `InverseSemigroup.ExelMonoid.instMonoid`,
  `InverseSemigroup.ExelMonoid.instStarMul`, `InverseSemigroup.ExelMonoid.instInverseSemigroup`,
  `InverseSemigroup.ExelMonoid.of`, `InverseSemigroup.ExelMonoid.mem_idempotents_iff`,
  `InverseSemigroup.ExelMonoid.naturalLE_iff`, `InverseSemigroup.ExelMonoid.minGroupCon_iff`,
  `InverseSemigroup.ExelMonoid.isFInverse`, `InverseSemigroup.ExelMonoid.sigmaMax_eq_of`,
  `InverseSemigroup.ExelMonoid.maxGroupQuotientMulEquiv`.
-/

@[expose] public section

/-! ### 1. Quotient Inverse Semigroups -/

namespace Con

section InverseSemigroupQuotient

variable {S : Type*} [InverseSemigroup S]

/-- Induced `Star` operation on the quotient `c.Quotient` of an inverse semigroup by a
multiplicative congruence `c`, using Wagner's automatic star-compatibility theorem. -/
instance instStarQuotient (c : Con S) : Star c.Quotient where
  star := Quotient.map' star fun _ _ h ↦ InverseSemigroup.star_rel_of_rel c h

/-- Coercion to `c.Quotient` commutes with `star`. -/
@[simp, grind =]
lemma coe_star (c : Con S) (x : S) :
    star (x : c.Quotient) = ((star x : S) : c.Quotient) := rfl

/-- Induced `InvolutiveStar` structure on `c.Quotient` for a congruence `c` on an inverse
semigroup. -/
instance instInvolutiveStarQuotient (c : Con S) : InvolutiveStar c.Quotient where
  star_involutive q := Con.induction_on q fun x ↦ by
    rw [coe_star, coe_star, star_star]

/-- Induced `StarMul` structure on `c.Quotient` for a congruence `c` on an inverse semigroup. -/
instance instStarMulQuotient (c : Con S) : StarMul c.Quotient where
  star_mul q₁ q₂ := Con.induction_on₂ q₁ q₂ fun x y ↦ by
    rw [← Con.coe_mul, coe_star, coe_star, coe_star, ← Con.coe_mul, star_mul]

/-- Induced `InverseSemigroup` structure on the quotient `c.Quotient` of an inverse semigroup by
any multiplicative congruence `c`. -/
instance instInverseSemigroupQuotient (c : Con S) : InverseSemigroup c.Quotient where
  mul_star_mul_self q := Con.induction_on q fun x ↦ by
    rw [coe_star, ← Con.coe_mul, ← Con.coe_mul, InverseSemigroup.mul_star_mul_self]
  comm_of_idempotent {u v} hu hv :=
    InverseSemigroup.comm_of_isIdempotentElem_quotient c hu hv

/-- The canonical quotient homomorphism `c.mkMulHom` preserves `star`. -/
lemma mkMulHom_star (c : Con S) (x : S) :
    c.mkMulHom (star x) = star (c.mkMulHom x) := rfl

/-- An element of the quotient inverse semigroup `c.Quotient` is idempotent if and only if it is
the image of an idempotent of `S` (Lallement's idempotent-lifting characterization). -/
theorem mem_idempotents_quotient_iff (c : Con S) {q : c.Quotient} :
    q ∈ InverseSemigroup.idempotents c.Quotient ↔
      ∃ e ∈ InverseSemigroup.idempotents S, (e : c.Quotient) = q := by
  refine ⟨fun hq ↦ InverseSemigroup.exists_mem_idempotents_mk_eq_of_isIdempotentElem c hq, ?_⟩
  rintro ⟨e, he, rfl⟩
  rw [InverseSemigroup.mem_idempotents_iff, ← Con.coe_mul,
    InverseSemigroup.mem_idempotents_iff.mp he]

/-- The quotient projection `S → c.Quotient` is monotone for the natural partial order
`InverseSemigroup.NaturalLE`. -/
theorem naturalLE_mk_of_naturalLE (c : Con S) {x y : S}
    (h : InverseSemigroup.NaturalLE x y) :
    InverseSemigroup.NaturalLE (x : c.Quotient) (y : c.Quotient) := by
  rw [InverseSemigroup.naturalLE_iff] at h ⊢
  rw [coe_star, ← Con.coe_mul, ← Con.coe_mul, ← h]

end InverseSemigroupQuotient

end Con

/-! ### 2. Natural Partial Order, Compatibility, and Idempotent-Pure Congruences -/

namespace InverseSemigroup

section NaturalOrderAndCompatibility

/-- The natural partial order `NaturalLE` bundled as a `PartialOrder S` (kept as a local
reducible definition rather than a global instance to avoid conflicting with existing orders). -/
@[instance_reducible]
def naturalPartialOrder (S : Type*) [InverseSemigroup S] : PartialOrder S where
  le := NaturalLE
  le_refl := NaturalLE.refl
  le_trans _ _ _ := NaturalLE.trans
  le_antisymm _ _ := NaturalLE.antisymm

variable {S : Type*} [InverseSemigroup S]

/-- For any two idempotents $e, f \in E(S)$, their product $e f$ is the greatest lower bound of
$\{e, f\}$ with respect to the natural partial order `NaturalLE`. -/
theorem isGLB_pair_of_mem_idempotents {e f : S} (he : e ∈ idempotents S)
    (hf : f ∈ idempotents S) :
    NaturalLE (e * f) e ∧ NaturalLE (e * f) f ∧
      ∀ u : S, NaturalLE u e → NaturalLE u f → NaturalLE u (e * f) := by
  refine ⟨(exists_mul_idempotent_iff (e * f) e).mp ⟨f, hf, rfl⟩,
    (exists_idempotent_mul_iff (e * f) f).mp ⟨e, he, rfl⟩, fun u hue huf ↦ ?_⟩
  have hu : u * u = u := isIdempotentElem_of_naturalLE he hue
  simpa only [hu] using hue.mul_mono huf

/-- Order-theoretic characterization of the minimum group congruence $\sigma$:
$s \mathrel{\sigma} t \iff \exists u \in S,\; u \le s \land u \le t$. -/
theorem minGroupCon_iff_exists_naturalLE {s t : S} :
    minGroupCon S s t ↔ ∃ u : S, NaturalLE u s ∧ NaturalLE u t := by
  refine ⟨fun h ↦ ?_, fun ⟨u, hus, hut⟩ ↦ ?_⟩
  · obtain ⟨e, he, hse⟩ := minGroupCon_iff.mp h
    refine ⟨s * e, (exists_mul_idempotent_iff (s * e) s).mp ⟨e, he, rfl⟩, ?_⟩
    rw [hse]
    exact (exists_mul_idempotent_iff (t * e) t).mp ⟨e, he, rfl⟩
  · refine minGroupCon_iff.mpr ⟨star u * u, star_mul_self_mem_idempotents u, ?_⟩
    rw [← mul_assoc, ← naturalLE_iff.mp hus, ← mul_assoc, ← naturalLE_iff.mp hut]

/-- A congruence $\rho$ on an inverse semigroup $S$ is idempotent-pure if and only if
$\rho$-related elements are always compatible ($s \mathrel{\rho} t \implies s \sim t$). -/
theorem isIdempotentPure_iff_le_areCompatible {ρ : Con S} :
    ρ.IsIdempotentPure ↔ ∀ ⦃s t : S⦄, ρ s t → AreCompatible s t := by
  refine ⟨fun hρ s t hst ↦ ⟨?_, ?_⟩, fun hcompat x e hxe he ↦ ?_⟩
  · exact hρ (ρ.mul (ρ.refl (star s)) (ρ.symm hst)) (star_mul_self_mem_idempotents s)
  · exact hρ (ρ.mul (ρ.refl s) (ρ.symm (star_rel_of_rel ρ hst)))
      (mul_star_self_mem_idempotents s)
  · have hse : ρ (star x) e := by
      have h1 := star_rel_of_rel ρ hxe
      rwa [star_eq_self_of_mem_idempotents he] at h1
    have hxx : ρ (x * star x) e := by
      have h1 := ρ.mul hxe hse
      rwa [he.eq] at h1
    have hrel : ρ x (x * star x) := ρ.trans hxe (ρ.symm hxx)
    have hstar_idem : star x ∈ idempotents S := by
      have h1 := (hcompat hrel).1
      rwa [← mul_assoc, star_mul_self_mul_star] at h1
    have hx_eq : x = star x := (star_star x).symm.trans (star_eq_self_of_mem_idempotents hstar_idem)
    exact hx_eq.symm ▸ hstar_idem

/-- Any two compatible elements of an inverse semigroup are related by the minimum group
congruence $\sigma$. -/
theorem areCompatible_imp_minGroupCon {s t : S} (h : AreCompatible s t) :
    minGroupCon S s t := by
  refine minGroupCon_iff.mpr ⟨(star s * s) * (star t * t),
    mul_mem_idempotents (star_mul_self_mem_idempotents s) (star_mul_self_mem_idempotents t), ?_⟩
  have hst_star : t * star s = s * star t := by
    simpa only [star_mul, star_star] using star_eq_self_of_mem_idempotents h.2
  calc
    s * ((star s * s) * (star t * t)) = (s * star s * s) * (star t * t) := by
      simp only [mul_assoc]
    _ = (s * star t) * t := by rw [InverseSemigroup.mul_star_mul_self s, mul_assoc]
    _ = ((s * star t) * (s * star t)) * t := by rw [mem_idempotents_iff.mp h.2]
    _ = ((t * star s) * (s * star t)) * t := by rw [hst_star]
    _ = t * ((star s * s) * (star t * t)) := by simp only [mul_assoc]

/-- Every idempotent-pure congruence $\rho$ on an inverse semigroup $S$ is contained in the
minimum group congruence $\sigma$. -/
theorem le_minGroupCon_of_isIdempotentPure {ρ : Con S} (hρ : ρ.IsIdempotentPure) :
    ρ ≤ minGroupCon S :=
  fun _ _ h ↦ areCompatible_imp_minGroupCon (isIdempotentPure_iff_le_areCompatible.mp hρ h)

/-- Elements comparable under the natural partial order `NaturalLE` are compatible. -/
theorem areCompatible_of_naturalLE {s t : S} (h : NaturalLE s t) : AreCompatible s t := by
  obtain ⟨e, he, hleft⟩ := (exists_idempotent_mul_iff s t).mpr h
  obtain ⟨f, hf, hright⟩ := (exists_mul_idempotent_iff s t).mpr h
  refine ⟨?_, ?_⟩
  · rw [hright, star_mul, star_eq_self_of_mem_idempotents hf, mul_assoc]
    exact mul_mem_idempotents hf (star_mul_self_mem_idempotents t)
  · rw [hleft, mul_assoc]
    exact mul_mem_idempotents he (mul_star_self_mem_idempotents t)

/-- The natural partial order on an inverse semigroup $S$ is discrete (`NaturalLE s t → s = t`)
if and only if $S$ has at most one idempotent. -/
theorem naturalLE_eq_iff_unique_idempotent :
    (∀ s t : S, NaturalLE s t → s = t) ↔
      ∀ e ∈ idempotents S, ∀ f ∈ idempotents S, e = f := by
  refine ⟨fun h e he f hf ↦ ?_, fun h s t hst ↦ ?_⟩
  · obtain ⟨hle_e, hle_f, _⟩ := isGLB_pair_of_mem_idempotents he hf
    exact (h _ _ hle_e).symm.trans (h _ _ hle_f)
  · obtain ⟨e, he, rfl⟩ := (exists_mul_idempotent_iff s t).mpr hst
    rw [h e he (star t * t) (star_mul_self_mem_idempotents t), ← mul_assoc,
      InverseSemigroup.mul_star_mul_self]

/-- A nonempty inverse semigroup $S$ has discrete natural partial order if and only if it admits
a two-sided identity element with respect to which `star` provides two-sided inverses. -/
theorem isGroup_iff_naturalLE_eq [Nonempty S] :
    (∀ s t : S, NaturalLE s t → s = t) ↔
      ∃ e : S, (∀ x : S, e * x = x ∧ x * e = x) ∧
        (∀ x : S, star x * x = e ∧ x * star x = e) := by
  rw [naturalLE_eq_iff_unique_idempotent]
  refine ⟨fun huniq ↦ ?_, fun ⟨e, he_id, he_inv⟩ f hf g hg ↦ ?_⟩
  · let a₀ : S := Classical.arbitrary S
    let e : S := star a₀ * a₀
    have he : e ∈ idempotents S := star_mul_self_mem_idempotents a₀
    have hinv : ∀ x : S, star x * x = e ∧ x * star x = e := fun x ↦
      ⟨huniq _ (star_mul_self_mem_idempotents x) e he,
        huniq _ (mul_star_self_mem_idempotents x) e he⟩
    refine ⟨e, fun x ↦ ⟨?_, ?_⟩, hinv⟩
    · rw [← (hinv x).2, InverseSemigroup.mul_star_mul_self]
    · rw [← (hinv x).1, ← mul_assoc, InverseSemigroup.mul_star_mul_self]
  · have h_eq_e : ∀ u ∈ idempotents S, u = e := fun u hu ↦ by
      calc
        u = e * u := (he_id u).1.symm
        _ = (star u * u) * u := by rw [(he_inv u).1]
        _ = star u * (u * u) := mul_assoc _ _ _
        _ = star u * u := by rw [mem_idempotents_iff.mp hu]
        _ = e := (he_inv u).1
    exact (h_eq_e f hf).trans (h_eq_e g hg).symm

/-- Construct a `Group` structure on a nonempty inverse semigroup whose natural partial order is
discrete, with inversion given by `star`. -/
@[instance_reducible]
noncomputable def groupOfTrivialNaturalLE [Nonempty S]
    (h : ∀ s t : S, NaturalLE s t → s = t) : Group S :=
  let e : S := star (Classical.arbitrary S) * Classical.arbitrary S
  have he : e ∈ idempotents S := star_mul_self_mem_idempotents _
  have huniq : ∀ f ∈ idempotents S, f = e := fun f hf ↦
    naturalLE_eq_iff_unique_idempotent.mp h f hf e he
  { one := e
    inv := star
    one_mul := fun x ↦ by
      change e * x = x
      rw [← huniq (x * star x) (mul_star_self_mem_idempotents x),
        InverseSemigroup.mul_star_mul_self]
    mul_one := fun x ↦ by
      change x * e = x
      rw [← huniq (star x * x) (star_mul_self_mem_idempotents x),
        ← mul_assoc, InverseSemigroup.mul_star_mul_self]
    inv_mul_cancel := fun x ↦ huniq (star x * x) (star_mul_self_mem_idempotents x) }

/-- Canonical `InverseSemigroup` structure on any group $G$, with `star g = g⁻¹`. -/
@[instance_reducible]
def ofGroup (G : Type*) [Group G] : InverseSemigroup G where
  star x := x⁻¹
  star_involutive := inv_inv
  star_mul := mul_inv_rev
  mul_star_mul_self x := by rw [mul_inv_cancel, one_mul]
  comm_of_idempotent {e f} he hf := by
    have he1 : e = 1 := mul_left_cancel (he.trans (mul_one e).symm)
    have hf1 : f = 1 := mul_left_cancel (hf.trans (mul_one f).symm)
    rw [he1, hf1]

/-- In a group $G$, the unique idempotent is $1$. -/
theorem mem_idempotents_ofGroup_iff {G : Type*} [Group G] {e : G} :
    e ∈ idempotents G ↔ e = 1 :=
  ⟨fun h ↦ mul_left_cancel (h.trans (mul_one e).symm),
    fun h ↦ by rw [h, mem_idempotents_iff, mul_one]⟩

/-- Under `InverseSemigroup.ofGroup G`, the natural partial order on a group $G$ is equality. -/
theorem naturalLE_ofGroup_iff {G : Type*} [Group G] {g h : G} :
    @NaturalLE G (ofGroup G) g h ↔ g = h := by
  let : InverseSemigroup G := ofGroup G
  rw [naturalLE_iff]
  change g = h * g⁻¹ * g ↔ g = h
  rw [mul_assoc, inv_mul_cancel, mul_one]

end NaturalOrderAndCompatibility

/-! ### 3. $F$-Inverse Semigroups and Monoids -/

section FInverse

/-- An inverse semigroup $S$ is an *$F$-inverse semigroup* if every congruence class of the minimum
group congruence $\sigma$ admits a maximum element with respect to the natural partial order
`NaturalLE`. -/
def IsFInverse (S : Type*) [InverseSemigroup S] : Prop :=
  ∀ s : S, ∃ m : S, minGroupCon S m s ∧ ∀ t : S, minGroupCon S t s → NaturalLE t m

/-- Definitional unfolding of `InverseSemigroup.IsFInverse`. -/
lemma isFInverse_def (S : Type*) [InverseSemigroup S] :
    IsFInverse S =
      ∀ s : S, ∃ m : S, minGroupCon S m s ∧
        ∀ t : S, minGroupCon S t s → NaturalLE t m := rfl

variable {S : Type*} [InverseSemigroup S]

/-- Characterization of `InverseSemigroup.IsFInverse`. -/
@[simp, grind =]
theorem isFInverse_iff :
    IsFInverse S ↔
      ∀ s : S, ∃ m : S, minGroupCon S m s ∧ ∀ t : S, minGroupCon S t s → NaturalLE t m :=
  Iff.rfl

namespace IsFInverse

/-- The unique maximum element of the $\sigma$-class $[s]_\sigma$ in an $F$-inverse semigroup. -/
noncomputable def sigmaMax (hF : IsFInverse S) (s : S) : S :=
  Classical.choose (hF s)

/-- `hF.sigmaMax s` lies in the same $\sigma$-class as `s`. -/
theorem sigmaMax_rel (hF : IsFInverse S) (s : S) : minGroupCon S (hF.sigmaMax s) s :=
  (Classical.choose_spec (hF s)).1

/-- Every element $\sigma$-equivalent to `s` lies below `hF.sigmaMax s` in `NaturalLE`. -/
theorem naturalLE_sigmaMax (hF : IsFInverse S) {s t : S} (h : minGroupCon S t s) :
    NaturalLE t (hF.sigmaMax s) :=
  (Classical.choose_spec (hF s)).2 t h

/-- Every element `s` lies below the maximum `hF.sigmaMax s` of its $\sigma$-class. -/
theorem self_naturalLE_sigmaMax (hF : IsFInverse S) (s : S) :
    NaturalLE s (hF.sigmaMax s) :=
  hF.naturalLE_sigmaMax ((minGroupCon S).refl s)

/-- Uniqueness of the maximum element in the $\sigma$-class of `s`. -/
theorem sigmaMax_unique (hF : IsFInverse S) {s m : S} (hrel : minGroupCon S m s)
    (hmax : ∀ t : S, minGroupCon S t s → NaturalLE t m) : m = hF.sigmaMax s :=
  NaturalLE.antisymm (hF.naturalLE_sigmaMax hrel) (hmax _ (hF.sigmaMax_rel s))

/-- Elements in the same $\sigma$-class have identical $\sigma$-maxima. -/
theorem sigmaMax_eq_of_minGroupCon (hF : IsFInverse S) {s t : S} (h : minGroupCon S s t) :
    hF.sigmaMax s = hF.sigmaMax t :=
  hF.sigmaMax_unique ((minGroupCon S).trans (hF.sigmaMax_rel s) h) fun _ hu ↦
    hF.naturalLE_sigmaMax ((minGroupCon S).trans hu ((minGroupCon S).symm h))

/-- Taking $\sigma$-maxima commutes with the involution `star`. -/
theorem sigmaMax_star (hF : IsFInverse S) (s : S) :
    hF.sigmaMax (star s) = star (hF.sigmaMax s) := by
  symm
  refine hF.sigmaMax_unique (star_rel_of_rel (minGroupCon S) (hF.sigmaMax_rel s)) fun t ht ↦ ?_
  have hst : minGroupCon S (star t) s := by
    simpa only [star_star] using star_rel_of_rel (minGroupCon S) ht
  simpa only [star_star] using (hF.naturalLE_sigmaMax hst).star_mono

/-- The $\sigma$-maximum of any idempotent is itself an idempotent. -/
theorem sigmaMax_mem_idempotents_of_mem_idempotents (hF : IsFInverse S) {e : S}
    (he : e ∈ idempotents S) : hF.sigmaMax e ∈ idempotents S := by
  let m : S := hF.sigmaMax e
  have hle : NaturalLE (m * star m) m :=
    hF.naturalLE_sigmaMax (minGroupCon_of_mem_idempotents (mul_star_self_mem_idempotents m) he)
  have heq : m * star m = m := eq_of_greenR_of_naturalLE (greenR_mul_star_self m).symm hle
  change m ∈ idempotents S
  rw [← heq]
  exact mul_star_self_mem_idempotents m

/-- Every $F$-inverse semigroup is $E$-unitary. -/
theorem isEUnitary (hF : IsFInverse S) : Semigroup.IsEUnitary S := by
  intro e s he hes
  have hse : minGroupCon S s e := by
    have h1 : minGroupCon S s (e * s) :=
      minGroupCon_iff_exists_left.mpr ⟨e, he, by rw [← mul_assoc, he.eq]⟩
    exact (minGroupCon S).trans h1 (minGroupCon_of_mem_idempotents hes he)
  exact isIdempotentElem_of_naturalLE (hF.sigmaMax_mem_idempotents_of_mem_idempotents he)
    (hF.naturalLE_sigmaMax hse)

/-- In every $F$-inverse semigroup, the minimum group congruence $\sigma$ is idempotent-pure. -/
theorem isIdempotentPure_minGroupCon (hF : IsFInverse S) : (minGroupCon S).IsIdempotentPure :=
  (isIdempotentPure_minGroupCon_iff S).mpr hF.isEUnitary

/-- Every nonempty $F$-inverse semigroup is a monoid: the maximum of the $\sigma$-class of
idempotents is a two-sided multiplicative identity. -/
theorem exists_one [Nonempty S] (hF : IsFInverse S) :
    ∃ u : S, ∀ x : S, u * x = x ∧ x * u = x := by
  let a₀ : S := Classical.arbitrary S
  let e₀ : S := star a₀ * a₀
  have he₀ : e₀ ∈ idempotents S := star_mul_self_mem_idempotents a₀
  let u : S := hF.sigmaMax e₀
  have hu_idem : u ∈ idempotents S := hF.sigmaMax_mem_idempotents_of_mem_idempotents he₀
  have hidem_fix : ∀ f ∈ idempotents S, u * f = f ∧ f * u = f := fun f hf ↦ by
    have hle : NaturalLE f u := hF.naturalLE_sigmaMax (minGroupCon_of_mem_idempotents hf he₀)
    have huf : u * f = f := by
      have h1 : f = u * star f * f := naturalLE_iff.mp hle
      rw [star_eq_self_of_mem_idempotents hf, mul_assoc, mem_idempotents_iff.mp hf] at h1
      exact h1.symm
    exact ⟨huf, (InverseSemigroup.comm_of_idempotent hf hu_idem).trans huf⟩
  refine ⟨u, fun x ↦ ⟨?_, ?_⟩⟩
  · calc
      u * x = u * ((x * star x) * x) := by rw [InverseSemigroup.mul_star_mul_self x]
      _ = (u * (x * star x)) * x := (mul_assoc _ _ _).symm
      _ = (x * star x) * x := by rw [(hidem_fix _ (mul_star_self_mem_idempotents x)).1]
      _ = x := InverseSemigroup.mul_star_mul_self x
  · calc
      x * u = (x * (star x * x)) * u := by
        rw [← mul_assoc, InverseSemigroup.mul_star_mul_self x]
      _ = x * ((star x * x) * u) := mul_assoc _ _ _
      _ = x * (star x * x) := by rw [(hidem_fix _ (star_mul_self_mem_idempotents x)).2]
      _ = x := by rw [← mul_assoc, InverseSemigroup.mul_star_mul_self x]

end IsFInverse

end FInverse

/-! ### 4. Exel's Monoid (Birget–Rhodes Prefix Expansion) -/

section ExelMonoid

/-- **Exel's monoid** (the Birget–Rhodes prefix expansion $\mathcal{S}(G)$) of a group $G$: pairs
$(A, g)$ where $A \subseteq G$ is a finite subset containing $1$ and $g$. -/
@[ext]
structure ExelMonoid (G : Type*) [Group G] where
  /-- The finite subset component $A \subseteq G$. -/
  subset : Finset G
  /-- The group component $g \in G$. -/
  val : G
  /-- The identity $1 \in G$ lies in `subset`. -/
  one_mem : (1 : G) ∈ subset
  /-- The group component `val` lies in `subset`. -/
  val_mem : val ∈ subset

namespace ExelMonoid

variable {G : Type*} [Group G]

/-- Identity element $(\{1\}, 1)$ of `ExelMonoid G`. -/
instance instOne : One (ExelMonoid G) where
  one :=
    { subset := {1}
      val := 1
      one_mem := Finset.mem_singleton_self 1
      val_mem := Finset.mem_singleton_self 1 }

/-- `ExelMonoid G` is inhabited by its identity element `1`. -/
instance instInhabited : Inhabited (ExelMonoid G) := ⟨1⟩

/-- The group component of `1 : ExelMonoid G` is `1`. -/
@[simp, grind =]
lemma one_val : (1 : ExelMonoid G).val = 1 := rfl

/-- The subset component of `1 : ExelMonoid G` is `{1}`. -/
@[simp, grind =]
lemma one_subset : (1 : ExelMonoid G).subset = {1} := rfl

/-- Multiplication in `ExelMonoid G`: $(A, g) \cdot (B, h) = (A \cup g B, g h)$. -/
noncomputable instance instMul : Mul (ExelMonoid G) where
  mul x y :=
    let _ := Classical.decEq G
    { subset := x.subset ∪ y.subset.image (x.val * ·)
      val := x.val * y.val
      one_mem := Finset.mem_union_left _ x.one_mem
      val_mem := Finset.mem_union_right _ (Finset.mem_image_of_mem _ y.val_mem) }

/-- The group component of a product in `ExelMonoid G` is the product of group components. -/
@[simp, grind =]
lemma mul_val (x y : ExelMonoid G) : (x * y).val = x.val * y.val := rfl

/-- Membership criterion for the subset component of a product in `ExelMonoid G`. -/
@[simp, grind =]
lemma mem_mul_subset_iff {x y : ExelMonoid G} {a : G} :
    a ∈ (x * y).subset ↔ a ∈ x.subset ∨ x.val⁻¹ * a ∈ y.subset := by
  classical
  change a ∈ x.subset ∪ y.subset.image (x.val * ·) ↔
    a ∈ x.subset ∨ x.val⁻¹ * a ∈ y.subset
  rw [Finset.mem_union, Finset.mem_image]
  refine or_congr_right
    ⟨fun ⟨b, hb, hba⟩ ↦ ?_, fun h ↦ ⟨x.val⁻¹ * a, h, mul_inv_cancel_left _ _⟩⟩
  simpa only [← hba, inv_mul_cancel_left] using hb

/-- Explicit formula for `(x * y).subset` whenever `[DecidableEq G]` is available. -/
lemma mul_subset [DecidableEq G] (x y : ExelMonoid G) :
    (x * y).subset = x.subset ∪ y.subset.image (x.val * ·) :=
  Finset.ext fun a ↦ by
    rw [mem_mul_subset_iff, Finset.mem_union, Finset.mem_image]
    refine or_congr_right
      ⟨fun h ↦ ⟨x.val⁻¹ * a, h, mul_inv_cancel_left _ _⟩, fun ⟨b, hb, hba⟩ ↦ ?_⟩
    simpa only [← hba, inv_mul_cancel_left] using hb

/-- `Monoid` structure on `ExelMonoid G`. -/
noncomputable instance instMonoid : Monoid (ExelMonoid G) where
  mul_assoc x y z := by
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (mul_assoc x.val y.val z.val)
    simp only [mem_mul_subset_iff, mul_val, mul_inv_rev, mul_assoc, or_assoc]
  one_mul x := by
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (one_mul x.val)
    simp only [mem_mul_subset_iff, one_subset, Finset.mem_singleton, one_val, inv_one, one_mul,
      or_iff_right_iff_imp]
    rintro rfl
    exact x.one_mem
  mul_one x := by
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (mul_one x.val)
    simp only [mem_mul_subset_iff, one_subset, Finset.mem_singleton, inv_mul_eq_one,
      or_iff_left_iff_imp]
    rintro rfl
    exact x.val_mem

/-- Involution in `ExelMonoid G`: $(A, g)^* = (g^{-1} A, g^{-1})$. -/
noncomputable instance instStar : Star (ExelMonoid G) where
  star x :=
    let _ := Classical.decEq G
    { subset := x.subset.image (x.val⁻¹ * ·)
      val := x.val⁻¹
      one_mem := Finset.mem_image.mpr ⟨x.val, x.val_mem, inv_mul_cancel x.val⟩
      val_mem := Finset.mem_image.mpr ⟨1, x.one_mem, mul_one x.val⁻¹⟩ }

/-- The group component of `star x` is `x.val⁻¹`. -/
@[simp, grind =]
lemma star_val (x : ExelMonoid G) : (star x).val = x.val⁻¹ := rfl

/-- Membership criterion for the subset component of `star x` in `ExelMonoid G`. -/
@[simp, grind =]
lemma mem_star_subset_iff {x : ExelMonoid G} {a : G} :
    a ∈ (star x).subset ↔ x.val * a ∈ x.subset := by
  classical
  change a ∈ x.subset.image (x.val⁻¹ * ·) ↔ x.val * a ∈ x.subset
  rw [Finset.mem_image]
  refine ⟨fun ⟨b, hb, hba⟩ ↦ ?_, fun h ↦ ⟨x.val * a, h, inv_mul_cancel_left _ _⟩⟩
  simpa only [← hba, mul_inv_cancel_left] using hb

/-- Explicit formula for `(star x).subset` whenever `[DecidableEq G]` is available. -/
lemma star_subset [DecidableEq G] (x : ExelMonoid G) :
    (star x).subset = x.subset.image (x.val⁻¹ * ·) :=
  Finset.ext fun a ↦ by
    rw [mem_star_subset_iff, Finset.mem_image]
    refine ⟨fun h ↦ ⟨x.val * a, h, inv_mul_cancel_left _ _⟩, fun ⟨b, hb, hba⟩ ↦ ?_⟩
    simpa only [← hba, mul_inv_cancel_left] using hb

/-- `StarMul` structure on `ExelMonoid G`. -/
noncomputable instance instStarMul : StarMul (ExelMonoid G) where
  star_involutive x := by
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (inv_inv x.val)
    simp only [mem_star_subset_iff, star_val, mul_inv_cancel_left]
  star_mul x y := by
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (mul_inv_rev x.val y.val)
    simp only [mem_star_subset_iff, mem_mul_subset_iff, mul_val, star_val, inv_inv, mul_assoc,
      inv_mul_cancel_left, or_comm]

/-- `InverseSemigroup` structure on `ExelMonoid G`. -/
noncomputable instance instInverseSemigroup : InverseSemigroup (ExelMonoid G) where
  mul_star_mul_self x := by
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (by rw [mul_val, mul_val, star_val,
      mul_inv_cancel, one_mul])
    simp only [mem_mul_subset_iff, mem_star_subset_iff, mul_val, star_val, mul_inv_cancel,
      inv_one, one_mul, mul_inv_cancel_left, or_self]
  comm_of_idempotent {e f} he hf := by
    have he1 : e.val = 1 :=
      mul_left_cancel ((congrArg val he).trans (mul_one e.val).symm)
    have hf1 : f.val = 1 :=
      mul_left_cancel ((congrArg val hf).trans (mul_one f.val).symm)
    refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (by simp only [mul_val, he1, hf1])
    simp only [mem_mul_subset_iff, he1, hf1, inv_one, one_mul, or_comm]

/-- Canonical generator $[g] = (\{1, g\}, g) \in \mathcal{S}(G)$ associated to $g \in G$. -/
noncomputable def of (g : G) : ExelMonoid G :=
  let _ := Classical.decEq G
  { subset := {1, g}
    val := g
    one_mem := Finset.mem_insert_self 1 {g}
    val_mem := Finset.mem_insert_of_mem (Finset.mem_singleton_self g) }

/-- The group component of `ExelMonoid.of g` is `g`. -/
@[simp, grind =]
lemma val_of (g : G) : (of g).val = g := rfl

/-- Membership criterion for the subset component of `ExelMonoid.of g`. -/
@[simp, grind =]
lemma mem_subset_of_iff {g a : G} : a ∈ (of g).subset ↔ a = 1 ∨ a = g := by
  classical
  change a ∈ ({1, g} : Finset G) ↔ a = 1 ∨ a = g
  rw [Finset.mem_insert, Finset.mem_singleton]

/-- Explicit formula for `(ExelMonoid.of g).subset` whenever `[DecidableEq G]` is available. -/
@[simp]
lemma subset_of [DecidableEq G] (g : G) : (of g).subset = {1, g} :=
  Finset.ext fun a ↦ by rw [mem_subset_of_iff, Finset.mem_insert, Finset.mem_singleton]

/-- `ExelMonoid.of 1` is the identity element `1 : ExelMonoid G`. -/
@[simp, grind =]
lemma of_one : of (1 : G) = 1 :=
  ExelMonoid.ext (Finset.ext fun a ↦ by
    simp only [mem_subset_of_iff, or_self, one_subset, Finset.mem_singleton]) rfl

/-- Involution of a canonical generator: `star (ExelMonoid.of g) = ExelMonoid.of g⁻¹`. -/
@[simp, grind =]
lemma star_of (g : G) : star (of g) = of g⁻¹ :=
  ExelMonoid.ext (Finset.ext fun a ↦ by
    have h1 : g * a = 1 ↔ a = g⁻¹ := by rw [← eq_inv_mul_iff_mul_eq, mul_one]
    simp only [mem_star_subset_iff, val_of, mem_subset_of_iff, h1, mul_eq_left, or_comm]) rfl

/-- Whenever `G` is nontrivial, `ExelMonoid G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (ExelMonoid G) :=
  let ⟨g, h, hne⟩ := exists_pair_ne G
  ⟨⟨of g, of h, fun heq ↦ hne (congrArg val heq)⟩⟩

/-- An element of `ExelMonoid G` is idempotent if and only if its group component is `1`. -/
theorem mem_idempotents_iff {x : ExelMonoid G} :
    x ∈ idempotents (ExelMonoid G) ↔ x.val = 1 := by
  refine ⟨fun hx ↦ mul_left_cancel ((congrArg val hx).trans (mul_one x.val).symm),
    fun hval ↦ ?_⟩
  rw [InverseSemigroup.mem_idempotents_iff]
  refine ExelMonoid.ext (Finset.ext fun a ↦ ?_) (by simp only [mul_val, hval, mul_one])
  simp only [mem_mul_subset_iff, hval, inv_one, one_mul, or_self]

/-- The natural partial order on `ExelMonoid G` is equality of group components together with
reverse inclusion of finite subsets. -/
theorem naturalLE_iff {x y : ExelMonoid G} :
    NaturalLE x y ↔ x.val = y.val ∧ y.subset ⊆ x.subset := by
  rw [InverseSemigroup.naturalLE_iff]
  refine ⟨fun h ↦ ⟨?_, fun a ha ↦ ?_⟩, fun ⟨hval, hsub⟩ ↦ ?_⟩
  · have hv := congrArg val h
    simpa only [mul_val, star_val, mul_assoc, inv_mul_cancel, mul_one] using hv
  · rw [h]
    exact mem_mul_subset_iff.mpr (Or.inl (mem_mul_subset_iff.mpr (Or.inl ha)))
  · refine ExelMonoid.ext (Finset.ext fun a ↦ ?_)
      (by rw [mul_val, mul_val, star_val, hval, mul_inv_cancel, one_mul])
    simp only [mem_mul_subset_iff, mem_star_subset_iff, star_val, hval,
      mul_inv_cancel_left, inv_inv, mul_assoc, or_self]
    exact ⟨fun ha ↦ Or.inr ha, fun h ↦ h.elim (fun ha ↦ hsub ha) id⟩

/-- Two elements of `ExelMonoid G` are related by the minimum group congruence $\sigma$ if and only
if they have the same group component. -/
theorem minGroupCon_iff {x y : ExelMonoid G} :
    minGroupCon (ExelMonoid G) x y ↔ x.val = y.val := by
  rw [minGroupCon_iff_exists_naturalLE]
  refine ⟨fun ⟨u, hux, huy⟩ ↦ (naturalLE_iff.mp hux).1.symm.trans (naturalLE_iff.mp huy).1,
    fun hval ↦ ?_⟩
  classical
  let u : ExelMonoid G :=
    { subset := x.subset ∪ y.subset
      val := x.val
      one_mem := Finset.mem_union_left _ x.one_mem
      val_mem := Finset.mem_union_left _ x.val_mem }
  exact ⟨u, naturalLE_iff.mpr ⟨rfl, Finset.subset_union_left⟩,
    naturalLE_iff.mpr ⟨hval, Finset.subset_union_right⟩⟩

private lemma naturalLE_of_minGroupCon {x t : ExelMonoid G}
    (ht : minGroupCon (ExelMonoid G) t x) : NaturalLE t (of x.val) := by
  have htv : t.val = x.val := minGroupCon_iff.mp ht
  refine naturalLE_iff.mpr ⟨htv, fun a ha ↦ ?_⟩
  rcases mem_subset_of_iff.mp ha with rfl | rfl
  · exact t.one_mem
  · exact htv ▸ t.val_mem

/-- In `ExelMonoid G`, the $\sigma$-maximum of any element `x` is the canonical generator
`ExelMonoid.of x.val`. -/
theorem sigmaMax_eq_of (hF : IsFInverse (ExelMonoid G)) (x : ExelMonoid G) :
    hF.sigmaMax x = of x.val :=
  (hF.sigmaMax_unique (s := x) (m := of x.val) (minGroupCon_iff.mpr rfl)
    fun _ ht ↦ naturalLE_of_minGroupCon ht).symm

end ExelMonoid

section ExelMonoidUniversal

/-- Exel's monoid `ExelMonoid G` is an $F$-inverse monoid for every group $G$. -/
theorem ExelMonoid.isFInverse (G : Type*) [Group G] : IsFInverse (ExelMonoid G) := fun x ↦
  ⟨ExelMonoid.of x.val, ExelMonoid.minGroupCon_iff.mpr rfl,
    fun _ ht ↦ ExelMonoid.naturalLE_of_minGroupCon ht⟩

/-- Canonical semigroup homomorphism `ExelMonoid G →ₙ* G` projecting $(A, g) \mapsto g$. -/
def ExelMonoid.valHom (G : Type*) [Group G] : ExelMonoid G →ₙ* G where
  toFun := ExelMonoid.val
  map_mul' _ _ := rfl

/-- Definitional unfolding of `ExelMonoid.valHom`. -/
lemma ExelMonoid.valHom_def (G : Type*) [Group G] :
    ExelMonoid.valHom G = ⟨ExelMonoid.val, fun _ _ ↦ rfl⟩ := rfl

/-- Evaluation of `ExelMonoid.valHom`. -/
@[simp, grind =]
lemma ExelMonoid.valHom_apply {G : Type*} [Group G] (x : ExelMonoid G) :
    ExelMonoid.valHom G x = x.val := rfl

/-- Canonical group isomorphism `MaxGroupQuotient (ExelMonoid G) ≃* G` identifying the maximal
group quotient of Exel's monoid $\mathcal{S}(G)$ with $G$. -/
noncomputable def ExelMonoid.maxGroupQuotientMulEquiv (G : Type*) [Group G] :
    MaxGroupQuotient (ExelMonoid G) ≃* G :=
  MonoidHom.toMulEquiv
    (MaxGroupQuotient.lift (ExelMonoid.valHom G))
    (MonoidHom.mk' (fun g : G ↦ mkMaxGroupQuotient (ExelMonoid.of g)) fun g h ↦ by
      rw [← map_mul, mkMaxGroupQuotient_eq_iff]
      exact ExelMonoid.minGroupCon_iff.mpr rfl)
    (MaxGroupQuotient.hom_ext fun x ↦ by
      change mkMaxGroupQuotient (ExelMonoid.of x.val) = mkMaxGroupQuotient x
      rw [mkMaxGroupQuotient_eq_iff]
      exact ExelMonoid.minGroupCon_iff.mpr rfl)
    (MonoidHom.ext fun g ↦ rfl)

/-- Forward evaluation of `ExelMonoid.maxGroupQuotientMulEquiv` on `mkMaxGroupQuotient x`. -/
@[simp, grind =]
lemma ExelMonoid.maxGroupQuotientMulEquiv_mk {G : Type*} [Group G] (x : ExelMonoid G) :
    ExelMonoid.maxGroupQuotientMulEquiv G (mkMaxGroupQuotient x) = x.val := rfl

/-- Inverse evaluation of `ExelMonoid.maxGroupQuotientMulEquiv` on `g : G`. -/
@[simp, grind =]
lemma ExelMonoid.maxGroupQuotientMulEquiv_symm_apply {G : Type*} [Group G] (g : G) :
    (ExelMonoid.maxGroupQuotientMulEquiv G).symm g =
      mkMaxGroupQuotient (ExelMonoid.of g) := rfl

end ExelMonoidUniversal

end ExelMonoid

/-! ### 5. Concrete `[Nontrivial]` Witnesses for `IsFInverse` -/

section NontrivialWitnesses

/-- Positive `[Nontrivial]` witness for `IsFInverse`: Exel's monoid over `Multiplicative ℤ` is an
$F$-inverse monoid. -/
theorem isFInverse_exelMonoid_multiplicative_int :
    IsFInverse (ExelMonoid (Multiplicative ℤ)) :=
  ExelMonoid.isFInverse (Multiplicative ℤ)

/-- Negative `[Nontrivial]` witness for `IsFInverse`: the symmetric inverse monoid
`PartialPerm ℕ` is not $F$-inverse (as it fails to be $E$-unitary). -/
theorem not_isFInverse_partialPerm_nat : ¬ IsFInverse (PartialPerm ℕ) := by
  intro hF
  have h0 : IsIdempotentElem (PartialPerm.partialId (∅ : Set ℕ)) :=
    PartialPerm.partialId_mem_idempotents ∅
  have h0mul : PartialPerm.partialId (∅ : Set ℕ) * PartialPerm.shift01 =
      PartialPerm.partialId (∅ : Set ℕ) :=
    PartialPerm.ext_mem_iff fun x y ↦ by
      simp only [PartialPerm.toPEquiv_mul, PEquiv.mem_trans,
        PartialPerm.mem_toPEquiv_partialId_iff, Set.mem_empty_iff_false, false_and, exists_false]
  exact not_mem_idempotents_shift01 (hF.isEUnitary h0 (h0mul.symm ▸ h0))

end NontrivialWitnesses

end InverseSemigroup
