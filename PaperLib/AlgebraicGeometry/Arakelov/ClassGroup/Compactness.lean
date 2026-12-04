module

public import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Topology

import PaperLib.AlgebraicGeometry.Arakelov.ClassGroup.Minkowski
import Mathlib.NumberTheory.NumberField.ClassNumber
import TauCeti.Algebra.Module.ZLattice.Quotient

/-!
# The Arakelov Class Group, Exact Sequence, Compactness, and Rationals

Let $K$ be a number field with ring of integers $\mathcal{O}_K$, trace-zero logarithmic hyperplane
$H_K \subseteq \mathbb{R}^{\Sigma_\infty(K)}$ (`TauCeti.singleParityCheckCode ℝ (InfinitePlace K)`),
and full logarithmic unit lattice $\Lambda_K \subseteq H_K$ (`TauCeti.fullUnitLattice K`).

This module constructs the Arakelov class group $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ as the
quotient of `NumberField.ArakelovDivisor K` by `ArakelovDivisor.principalSubgroup K`, descends the
Arakelov degree and ideal-class homomorphisms to $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ and its
degree-zero subgroup $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$, establishes the global exact
sequence relating $\mu(K)$, $\mathcal{O}_K^\times$, the archimedean unit torus $H_K / \Lambda_K$,
$\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$, and $\mathrm{Cl}(\mathcal{O}_K)$, proves compactness
and Hausdorff separation of both $H_K / \Lambda_K$ and $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$,
and deduces the triviality of $\widehat{\mathrm{Pic}}^0(\mathbb{Z})$ together with the isomorphism
$\widehat{\deg} : \widehat{\mathrm{Pic}}(\mathbb{Z}) \xrightarrow{\sim} \mathbb{R}$.

## Main declarations

- `NumberField.ArakelovClassGroup`, `NumberField.ArakelovClassGroup.mk`,
  `NumberField.ArakelovClassGroup.degree`, `NumberField.ArakelovClassGroup.toClassGroup`: the
  Arakelov class group $\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ and its descended Arakelov degree
  and forgetful class-group homomorphisms.
- `NumberField.ArakelovPicZero`, `NumberField.ArakelovPicZero.toClassGroup`,
  `NumberField.ArakelovPicZero.mkDegreeZero`,
  `NumberField.ArakelovPicZero.isQuotientMap_mkDegreeZero`: the degree-zero Arakelov class group
  $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K) = \ker(\widehat{\deg})$, its forgetful homomorphism
  $\pi_{\mathrm{Cl}}^0$, and the quotient-map identification from $\ker(\widehat{\deg})$.
- `NumberField.archToPicZero`, `NumberField.unitTorusAddEquivKerToClassGroup`,
  `NumberField.unitTorusContinuousAddEquivKerToClassGroup`: the archimedean homomorphism
  $\alpha_K : H_K \to \widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$ and the topological group
  isomorphism $H_K / \Lambda_K \simeqₜ+ \ker(\pi_{\mathrm{Cl}}^0)$.
- `NumberField.ArakelovClassGroup.instT2Space`, `NumberField.instCompactSpaceUnitTorus`,
  `NumberField.instT2SpaceUnitTorus`, `NumberField.instCompactSpaceArakelovPicZero`,
  `NumberField.instT2SpaceArakelovPicZero`: compactness and Hausdorff separation for
  $H_K / \Lambda_K$ and $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$.
- `NumberField.instSubsingletonArakelovPicZeroRat`, `NumberField.instUniqueArakelovPicZeroRat`,
  `NumberField.arakelovClassGroupRatAddEquivReal`: triviality of
  $\widehat{\mathrm{Pic}}^0(\mathbb{Z})$ and the canonical group isomorphism
  $\widehat{\mathrm{Pic}}(\mathbb{Z}) \simeq+ \mathbb{R}$.
-/

@[expose] public section

open IsDedekindDomain NumberField Topology
open scoped nonZeroDivisors

namespace NumberField

private lemma exists_ringOfIntegers_unit_of_toPrincipalIdeal_eq_one
    {K : Type*} [Field K] [NumberField K] {f : Kˣ}
    (h : toPrincipalIdeal (𝓞 K) K f = 1) :
    ∃ u : (𝓞 K)ˣ, (u : K) = (f : K) := by
  have hval : (toPrincipalIdeal (𝓞 K) K f : FractionalIdeal (𝓞 K)⁰ K) = 1 :=
    congrArg Units.val h
  have hmem1 : (f : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [← hval, coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
  have hmem2 : ((f⁻¹ : Kˣ) : K) ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    have hval' : (toPrincipalIdeal (𝓞 K) K f⁻¹ : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      rw [map_inv, h, inv_one, Units.val_one]
    rw [← hval', coe_toPrincipalIdeal]; exact FractionalIdeal.mem_spanSingleton_self _ _
  obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem1
  obtain ⟨b, hb⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hmem2
  have hab : a * b = 1 := IsFractionRing.injective (𝓞 K) K
    (by rw [map_mul, map_one, ha, hb, Units.mul_inv])
  exact ⟨⟨a, b, hab, mul_comm a b ▸ hab⟩, ha⟩

private lemma toPrincipalIdeal_coe_ringOfIntegers_unit
    {K : Type*} [Field K] [NumberField K] (u : (𝓞 K)ˣ) :
    toPrincipalIdeal (𝓞 K) K (Units.map (algebraMap (𝓞 K) K).toMonoidHom u) = 1 := by
  apply Units.ext
  rw [coe_toPrincipalIdeal, Units.val_one]
  refine le_antisymm
    (FractionalIdeal.spanSingleton_le_iff_mem.mpr
      ((FractionalIdeal.mem_one_iff (𝓞 K)⁰).mpr ⟨u, rfl⟩)) fun x hx ↦ ?_
  obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_one_iff (𝓞 K)⁰).mp hx
  refine (FractionalIdeal.mem_spanSingleton (𝓞 K)⁰).mpr ⟨r * ↑u⁻¹, ?_⟩
  rw [Algebra.smul_def, map_mul, mul_assoc]
  change algebraMap (𝓞 K) K r * (algebraMap (𝓞 K) K ↑u⁻¹ * algebraMap (𝓞 K) K ↑u) = _
  rw [← map_mul, Units.inv_mul, map_one, mul_one]

/-- The Arakelov class group (or arithmetic Picard group) $\widehat{\mathrm{Pic}}(\mathcal{O}_K) :=
\mathrm{Div}_{\mathrm{Ar}}(K) / \widehat{\mathrm{P}}(K)$ of a number field $K$. -/
noncomputable def ArakelovClassGroup (K : Type*) [Field K] [NumberField K] : Type _ :=
  ArakelovDivisor K ⧸ ArakelovDivisor.principalSubgroup K

namespace ArakelovClassGroup

variable {K : Type*} [Field K] [NumberField K]

/-- Abelian group structure on `ArakelovClassGroup K`. -/
noncomputable instance instAddCommGroup : AddCommGroup (ArakelovClassGroup K) :=
  QuotientAddGroup.Quotient.addCommGroup (ArakelovDivisor.principalSubgroup K)

/-- Inhabited instance on `ArakelovClassGroup K` with default element `0`. -/
noncomputable instance instInhabited : Inhabited (ArakelovClassGroup K) := ⟨0⟩

/-- Quotient topology on `ArakelovClassGroup K` induced from `ArakelovDivisor K`. -/
noncomputable instance instTopologicalSpace : TopologicalSpace (ArakelovClassGroup K) :=
  QuotientAddGroup.instTopologicalSpace (ArakelovDivisor.principalSubgroup K)

/-- `ArakelovClassGroup K` is a topological abelian group under the quotient topology. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (ArakelovClassGroup K) :=
  QuotientAddGroup.instIsTopologicalAddGroup (ArakelovDivisor.principalSubgroup K)

/-- `ArakelovClassGroup K` is a Hausdorff topological space since $\widehat{\mathrm{P}}(K)$ is
closed in `ArakelovDivisor K`. -/
instance instT2Space : T2Space (ArakelovClassGroup K) := by
  have : IsClosed (ArakelovDivisor.principalSubgroup K : Set (ArakelovDivisor K)) :=
    ArakelovDivisor.isClosed_principalSubgroup
  change T2Space (ArakelovDivisor K ⧸ ArakelovDivisor.principalSubgroup K)
  infer_instance

/-- The canonical quotient homomorphism $\mathrm{Div}_{\mathrm{Ar}}(K) \to+
\widehat{\mathrm{Pic}}(\mathcal{O}_K)$. -/
noncomputable def mk : ArakelovDivisor K →+ ArakelovClassGroup K :=
  QuotientAddGroup.mk' (ArakelovDivisor.principalSubgroup K)

/-- Definitional equality expressing `ArakelovClassGroup.mk` via `QuotientAddGroup.mk'`. -/
lemma mk_def : mk (K := K) = QuotientAddGroup.mk' (ArakelovDivisor.principalSubgroup K) := rfl

/-- Surjectivity of the quotient projection `ArakelovClassGroup.mk`. -/
theorem mk_surjective : Function.Surjective (mk (K := K)) :=
  QuotientAddGroup.mk'_surjective (ArakelovDivisor.principalSubgroup K)

/-- Quotient induction principle for `ArakelovClassGroup K`. -/
@[elab_as_elim]
theorem induction_on {P : ArakelovClassGroup K → Prop} (x : ArakelovClassGroup K)
    (h : ∀ D : ArakelovDivisor K, P (mk D)) : P x :=
  QuotientAddGroup.induction_on x h

/-- The projection `ArakelovClassGroup.mk` is an open quotient map. -/
theorem isOpenQuotientMap_mk : IsOpenQuotientMap (mk (K := K)) :=
  QuotientAddGroup.isOpenQuotientMap_mk (N := ArakelovDivisor.principalSubgroup K)

/-- Continuity of the quotient projection `ArakelovClassGroup.mk`. -/
theorem continuous_mk : Continuous (mk (K := K)) := isOpenQuotientMap_mk.continuous

/-- A divisor class `mk D` vanishes iff `D` lies in `ArakelovDivisor.principalSubgroup K`. -/
@[simp, grind =]
lemma mk_eq_zero_iff {D : ArakelovDivisor K} :
    mk D = 0 ↔ D ∈ ArakelovDivisor.principalSubgroup K :=
  QuotientAddGroup.eq_zero_iff (N := ArakelovDivisor.principalSubgroup K) D

/-- Two Arakelov divisors have equal class in `ArakelovClassGroup K` iff they are linearly
equivalent. -/
lemma mk_eq_mk_iff {D E : ArakelovDivisor K} :
    mk D = mk E ↔ D.LinearlyEquivalent E := by
  rw [← sub_eq_zero, ← map_sub, mk_eq_zero_iff, ArakelovDivisor.linearlyEquivalent_def]

/-- Every principal Arakelov divisor maps to `0` in `ArakelovClassGroup K`. -/
@[simp, grind =]
lemma mk_principalDivisor (f : Kˣ) : mk (ArakelovDivisor.principalDivisor f) = 0 :=
  mk_eq_zero_iff.mpr ⟨f, rfl⟩

/-- The descended Arakelov degree homomorphism $\widehat{\deg} :
\widehat{\mathrm{Pic}}(\mathcal{O}_K) \to+ \mathbb{R}$. -/
noncomputable def degree : ArakelovClassGroup K →+ ℝ :=
  QuotientAddGroup.lift (ArakelovDivisor.principalSubgroup K) ArakelovDivisor.degree <| by
    intro D hD
    obtain ⟨f, rfl⟩ := ArakelovDivisor.mem_principalSubgroup.mp hD
    exact ArakelovDivisor.degree_principalDivisor f

/-- Definitional formula expressing `ArakelovClassGroup.degree` as a `QuotientAddGroup.lift`. -/
lemma degree_def :
    degree (K := K) =
      QuotientAddGroup.lift (ArakelovDivisor.principalSubgroup K) ArakelovDivisor.degree
        (fun _ hD ↦ by
          obtain ⟨f, rfl⟩ := ArakelovDivisor.mem_principalSubgroup.mp hD
          exact ArakelovDivisor.degree_principalDivisor f) := rfl

/-- Evaluating `ArakelovClassGroup.degree` on `mk D` recovers `D.degree`. -/
@[simp, grind =]
lemma degree_mk (D : ArakelovDivisor K) : degree (mk D) = D.degree := rfl

/-- Continuity of $\widehat{\deg} : \widehat{\mathrm{Pic}}(\mathcal{O}_K) \to \mathbb{R}$. -/
theorem continuous_degree : Continuous (degree (K := K)) :=
  (isOpenQuotientMap_mk (K := K)).isQuotientMap.continuous_iff.mpr ArakelovDivisor.continuous_degree

/-- Surjectivity of $\widehat{\deg} : \widehat{\mathrm{Pic}}(\mathcal{O}_K) \to \mathbb{R}$. -/
theorem degree_surjective : Function.Surjective (ArakelovClassGroup.degree (K := K)) := fun t ↦ by
  obtain ⟨D, hD⟩ := ArakelovDivisor.degree_surjective (K := K) t
  exact ⟨mk D, by rw [degree_mk, hD]⟩

/-- `ArakelovClassGroup K` is nontrivial for every number field `K` since $\widehat{\deg}$
surjects onto $\mathbb{R}$. -/
instance instNontrivial : Nontrivial (ArakelovClassGroup K) :=
  (degree_surjective (K := K)).nontrivial

/-- The forgetful class-group homomorphism $\pi_{\mathrm{Cl}} :
\widehat{\mathrm{Pic}}(\mathcal{O}_K) \to+ \mathrm{Additive}(\mathrm{Cl}(\mathcal{O}_K))$ sending
$[D]$ to $[\mathcal{O}_K(D)]$. -/
noncomputable def toClassGroup : ArakelovClassGroup K →+ Additive (ClassGroup (𝓞 K)) :=
  QuotientAddGroup.lift (ArakelovDivisor.principalSubgroup K)
    { toFun := fun D ↦ Additive.ofMul (ClassGroup.mk K D.fractionalIdeal)
      map_zero' := by simp [ArakelovDivisor.fractionalIdeal_zero]
      map_add' := fun D E ↦ by rw [ArakelovDivisor.fractionalIdeal_add, map_mul, ofMul_mul] } <| by
    intro D hD
    obtain ⟨f, rfl⟩ := ArakelovDivisor.mem_principalSubgroup.mp hD
    change Additive.ofMul (ClassGroup.mk K (ArakelovDivisor.principalDivisor f).fractionalIdeal) = 0
    rw [ArakelovDivisor.fractionalIdeal_principalDivisor, map_inv, ofMul_inv, neg_eq_zero,
      ofMul_eq_zero, ClassGroup.mk_eq_one_iff]
    exact ⟨(f : K), by rw [coe_toPrincipalIdeal, FractionalIdeal.coeToSubmodule_spanSingleton]⟩

/-- Evaluating `ArakelovClassGroup.toClassGroup` on `mk D` yields the ideal class of
`D.fractionalIdeal`. -/
@[simp, grind =]
lemma toClassGroup_mk (D : ArakelovDivisor K) :
    toClassGroup (mk D) = Additive.ofMul (ClassGroup.mk K D.fractionalIdeal) := rfl

/-- Openness of $\ker(\pi_{\mathrm{Cl}})$ in `ArakelovClassGroup K`. -/
theorem isOpen_ker_toClassGroup :
    IsOpen ((toClassGroup (K := K)).ker : Set (ArakelovClassGroup K)) := by
  let _ : TopologicalSpace (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⊥
  have : DiscreteTopology (HeightOneSpectrum (𝓞 K) →₀ ℤ) := ⟨rfl⟩
  rw [← (isOpenQuotientMap_mk (K := K)).isQuotientMap.isOpen_preimage]
  have hpre : mk ⁻¹' ((toClassGroup (K := K)).ker : Set (ArakelovClassGroup K)) =
      ArakelovDivisor.finPart ⁻¹'
        {d : HeightOneSpectrum (𝓞 K) →₀ ℤ |
          ClassGroup.mk K (ArakelovDivisor.ofFinite d).fractionalIdeal = 1} := by
    ext D
    simp only [Set.mem_preimage, SetLike.mem_coe, AddMonoidHom.mem_ker, toClassGroup_mk,
      ofMul_eq_zero, Set.mem_ofPred_eq]
    have hD : D.fractionalIdeal = (ArakelovDivisor.ofFinite D.finPart).fractionalIdeal := by
      conv_lhs => rw [← ArakelovDivisor.ofFinite_finPart_add_ofInfinite_infPart D]
      rw [ArakelovDivisor.fractionalIdeal_add, ArakelovDivisor.fractionalIdeal_ofInfinite, mul_one]
    rw [hD]
  rw [hpre]
  exact (isOpen_discrete _).preimage ArakelovDivisor.continuous_finPart_discrete

end ArakelovClassGroup

/-- The degree-zero Arakelov class group $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K) :=
\ker(\widehat{\deg} : \widehat{\mathrm{Pic}}(\mathcal{O}_K) \to \mathbb{R})$. -/
noncomputable def ArakelovPicZero (K : Type*) [Field K] [NumberField K] :
    AddSubgroup (ArakelovClassGroup K) :=
  (ArakelovClassGroup.degree (K := K)).ker

/-- Definitional equality `ArakelovPicZero K = (ArakelovClassGroup.degree (K := K)).ker`. -/
lemma arakelovPicZero_def (K : Type*) [Field K] [NumberField K] :
    ArakelovPicZero K = (ArakelovClassGroup.degree (K := K)).ker := rfl

namespace ArakelovPicZero

variable {K : Type*} [Field K] [NumberField K]

/-- An element of `ArakelovClassGroup K` lies in `ArakelovPicZero K` iff its degree is `0`. -/
@[simp, grind =]
lemma mem_arakelovPicZero {x : ArakelovClassGroup K} :
    x ∈ ArakelovPicZero K ↔ ArakelovClassGroup.degree x = 0 := Iff.rfl

/-- The restricted forgetful class-group homomorphism $\pi_{\mathrm{Cl}}^0 :
\widehat{\mathrm{Pic}}^0(\mathcal{O}_K) \to+ \mathrm{Additive}(\mathrm{Cl}(\mathcal{O}_K))$. -/
noncomputable def toClassGroup : ArakelovPicZero K →+ Additive (ClassGroup (𝓞 K)) :=
  (ArakelovClassGroup.toClassGroup (K := K)).comp (ArakelovPicZero K).subtype

/-- Definitional formula expressing `ArakelovPicZero.toClassGroup` as a restriction. -/
lemma toClassGroup_def :
    toClassGroup (K := K) =
      (ArakelovClassGroup.toClassGroup (K := K)).comp (ArakelovPicZero K).subtype := rfl

/-- Evaluation formula for `ArakelovPicZero.toClassGroup`. -/
@[simp, grind =]
lemma toClassGroup_apply (x : ArakelovPicZero K) :
    toClassGroup x = ArakelovClassGroup.toClassGroup x.1 := rfl

/-- Surjectivity of $\pi_{\mathrm{Cl}}^0 : \widehat{\mathrm{Pic}}^0(\mathcal{O}_K) \to
\mathrm{Additive}(\mathrm{Cl}(\mathcal{O}_K))$. -/
theorem toClassGroup_surjective : Function.Surjective (toClassGroup (K := K)) := by
  intro c
  refine ClassGroup.induction (R := 𝓞 K) K
    (P := fun c₀ ↦ ∃ x : ArakelovPicZero K, toClassGroup x = Additive.ofMul c₀)
    (fun I ↦ ?_) (Additive.toMul c)
  let D₀ : ArakelovDivisor K := ArakelovDivisor.ofFractionalIdeal I
  let t : ℝ := -D₀.degree
  let D : ArakelovDivisor K :=
    D₀ + ArakelovDivisor.ofInfinite fun _ ↦ t / (Module.finrank ℚ K : ℝ)
  have hdeg : D.degree = 0 := by
    rw [map_add, ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul, ← Nat.cast_sum,
      InfinitePlace.sum_mult_eq, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')]
    simp [t]
  have hfrac : D.fractionalIdeal = I := by
    rw [ArakelovDivisor.fractionalIdeal_add, ArakelovDivisor.fractionalIdeal_ofFractionalIdeal,
      ArakelovDivisor.fractionalIdeal_ofInfinite, mul_one]
  exact ⟨⟨ArakelovClassGroup.mk D, by simp [hdeg]⟩, by simp [hfrac]⟩

/-- Openness of $\ker(\pi_{\mathrm{Cl}}^0)$ in `ArakelovPicZero K`. -/
theorem isOpen_ker_toClassGroup :
    IsOpen ((toClassGroup (K := K)).ker : Set (ArakelovPicZero K)) :=
  ArakelovClassGroup.isOpen_ker_toClassGroup.preimage continuous_subtype_val

/-- The canonical projection from degree-zero Arakelov divisors $\ker(\widehat{\deg}) \subseteq
\mathrm{Div}_{\mathrm{Ar}}(K)$ onto $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
noncomputable def mkDegreeZero :
    (ArakelovDivisor.degree (K := K)).ker →+ ArakelovPicZero K where
  toFun D := ⟨ArakelovClassGroup.mk D.1, by
    rw [mem_arakelovPicZero, ArakelovClassGroup.degree_mk]; exact D.2⟩
  map_zero' := by ext; simp
  map_add' D E := by ext; simp

/-- Coercing `mkDegreeZero D` to `ArakelovClassGroup K` gives `ArakelovClassGroup.mk D.1`. -/
@[simp, grind =]
lemma mkDegreeZero_apply_coe (D : (ArakelovDivisor.degree (K := K)).ker) :
    (mkDegreeZero D : ArakelovClassGroup K) = ArakelovClassGroup.mk D.1 := rfl

/-- The subtype topology on $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K) \subseteq
\widehat{\mathrm{Pic}}(\mathcal{O}_K)$ agrees with the quotient topology induced from
$\ker(\widehat{\deg} : \mathrm{Div}_{\mathrm{Ar}}(K) \to \mathbb{R})$ via `mkDegreeZero`. -/
theorem isQuotientMap_mkDegreeZero : IsQuotientMap (mkDegreeZero (K := K)) := by
  have hopen : IsOpenMap (ArakelovClassGroup.mk (K := K)) :=
    (ArakelovClassGroup.isOpenQuotientMap_mk (K := K)).isOpenMap
  have hcont : Continuous (mkDegreeZero (K := K)) :=
    (ArakelovClassGroup.continuous_mk.comp continuous_subtype_val).subtype_mk _
  have hsurj : Function.Surjective (mkDegreeZero (K := K)) := by
    rintro ⟨x, hx⟩
    obtain ⟨D, rfl⟩ := ArakelovClassGroup.mk_surjective x
    rw [mem_arakelovPicZero, ArakelovClassGroup.degree_mk] at hx
    exact ⟨⟨D, hx⟩, rfl⟩
  have hopen_sub : IsOpenMap (mkDegreeZero (K := K)) := by
    rintro U ⟨V, hV_open, rfl⟩
    rw [isOpen_induced_iff]
    refine ⟨ArakelovClassGroup.mk '' V, hopen V hV_open, ?_⟩
    ext ⟨x, hx⟩
    simp only [Set.mem_preimage, Set.mem_image, Subtype.ext_iff, mkDegreeZero_apply_coe]
    constructor
    · rintro ⟨E, hEV, rfl⟩
      have hE_deg : E.degree = 0 := by
        rw [mem_arakelovPicZero, ArakelovClassGroup.degree_mk] at hx
        exact hx
      exact ⟨⟨E, hE_deg⟩, hEV, rfl⟩
    · rintro ⟨⟨E, _⟩, hEV, rfl⟩
      exact ⟨E, hEV, rfl⟩
  exact hopen_sub.isQuotientMap hcont hsurj

end ArakelovPicZero

/-- Surjectivity of the full forgetful class-group homomorphism $\pi_{\mathrm{Cl}} :
\widehat{\mathrm{Pic}}(\mathcal{O}_K) \to \mathrm{Additive}(\mathrm{Cl}(\mathcal{O}_K))$. -/
theorem ArakelovClassGroup.toClassGroup_surjective {K : Type*} [Field K] [NumberField K] :
    Function.Surjective (ArakelovClassGroup.toClassGroup (K := K)) := fun c ↦ by
  obtain ⟨x, hx⟩ := ArakelovPicZero.toClassGroup_surjective (K := K) c
  exact ⟨x.1, hx⟩

section ExactSequenceAndCompactness

variable (K : Type*) [Field K] [NumberField K]

/-- The archimedean homomorphism $\alpha_K : H_K \to+ \widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$
sending $v \in H_K$ to the class of $(0, w \mapsto v_w / n_w)$. -/
noncomputable def archToPicZero :
    TauCeti.singleParityCheckCode ℝ (InfinitePlace K) →+ ArakelovPicZero K where
  toFun v := ⟨ArakelovClassGroup.mk
    (ArakelovDivisor.ofInfinite fun w ↦ v.val w / (w.mult : ℝ)), by
      rw [ArakelovPicZero.mem_arakelovPicZero, ArakelovClassGroup.degree_mk,
        ArakelovDivisor.degree_ofInfinite]
      have hcongr : (∑ w : InfinitePlace K, (w.mult : ℝ) * (v.val w / (w.mult : ℝ))) =
          ∑ w : InfinitePlace K, v.val w :=
        Finset.sum_congr rfl fun w _ ↦ mul_div_cancel₀ _ InfinitePlace.mult_coe_ne_zero
      rw [hcongr]
      exact (TauCeti.mem_singleParityCheckCode ℝ (InfinitePlace K)).mp v.property⟩
  map_zero' := by ext; simp [show (fun _ : InfinitePlace K ↦ (0 : ℝ)) = 0 from rfl]
  map_add' u v := by
    ext
    change ArakelovClassGroup.mk
        (ArakelovDivisor.ofInfinite fun w ↦ (u.val w + v.val w) / (w.mult : ℝ)) =
      ArakelovClassGroup.mk (ArakelovDivisor.ofInfinite fun w ↦ u.val w / (w.mult : ℝ)) +
        ArakelovClassGroup.mk (ArakelovDivisor.ofInfinite fun w ↦ v.val w / (w.mult : ℝ))
    have hfun : (fun w : InfinitePlace K ↦ (u.val w + v.val w) / (w.mult : ℝ)) =
        (fun w ↦ u.val w / (w.mult : ℝ)) + fun w ↦ v.val w / (w.mult : ℝ) := by
      ext w; simp [add_div]
    rw [hfun, map_add, map_add]

/-- Coercing `archToPicZero K v` to `ArakelovClassGroup K` gives the class of the purely
archimedean divisor $w \mapsto v_w / n_w$. -/
@[simp, grind =]
lemma archToPicZero_apply_coe (v : TauCeti.singleParityCheckCode ℝ (InfinitePlace K)) :
    (archToPicZero K v : ArakelovClassGroup K) =
      ArakelovClassGroup.mk (ArakelovDivisor.ofInfinite fun w ↦ v.val w / (w.mult : ℝ)) := rfl

/-- Continuity of $\alpha_K : H_K \to \widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
theorem continuous_archToPicZero : Continuous (archToPicZero K) := by
  refine Continuous.subtype_mk (ArakelovClassGroup.continuous_mk.comp
    (ArakelovDivisor.continuous_ofInfinite.comp ?_)) _
  exact continuous_pi fun w ↦ ((continuous_apply w).comp continuous_subtype_val).div_const _

/-- Kernel characterization $\ker(\alpha_K) = \mathrm{im}(\ell_K)$ at $H_K$. -/
theorem ker_archToPicZero_eq_range_negUnitLogHom :
    (archToPicZero K).ker = (negUnitLogHom K).range := by
  ext v
  rw [AddMonoidHom.mem_ker, Subtype.ext_iff, archToPicZero_apply_coe, AddSubgroup.coe_zero,
    ArakelovClassGroup.mk_eq_zero_iff, ArakelovDivisor.mem_principalSubgroup,
    AddMonoidHom.mem_range]
  constructor
  · rintro ⟨f, hf⟩
    have hprin : toPrincipalIdeal (𝓞 K) K f = 1 := by
      have hid : (ArakelovDivisor.principalDivisor f).fractionalIdeal = 1 := by
        rw [hf, ArakelovDivisor.fractionalIdeal_ofInfinite]
      rwa [ArakelovDivisor.fractionalIdeal_principalDivisor, inv_eq_one] at hid
    obtain ⟨u, hu⟩ := exists_ringOfIntegers_unit_of_toPrincipalIdeal_eq_one hprin
    refine ⟨Additive.ofMul u, Subtype.ext (funext fun w ↦ ?_)⟩
    have hinf : -Real.log (w (f : K)) = v.val w / (w.mult : ℝ) := by
      simpa using congrFun (congrArg ArakelovDivisor.infPart hf) w
    rw [negUnitLogHom_apply_val, toMul_ofMul, hu]
    have hv : v.val w = (w.mult : ℝ) * (-Real.log (w (f : K))) := by
      rw [hinf, mul_div_cancel₀ _ InfinitePlace.mult_coe_ne_zero]
    linarith
  · rintro ⟨u, rfl⟩
    let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u.toMul
    refine ⟨uK, ?_⟩
    have huK_id := toPrincipalIdeal_coe_ringOfIntegers_unit u.toMul
    ext p
    · rw [ArakelovDivisor.principalDivisor_finPart_apply, huK_id, Units.val_one,
        FractionalIdeal.count_one, ArakelovDivisor.ofInfinite_finPart, Finsupp.coe_zero,
        Pi.zero_apply]
    · rw [ArakelovDivisor.principalDivisor_infPart_apply, ArakelovDivisor.ofInfinite_infPart,
        negUnitLogHom_apply_val]
      have hm : (p.mult : ℝ) ≠ 0 := InfinitePlace.mult_coe_ne_zero
      have hcoe : (uK : K) = (u.toMul : K) := rfl
      rw [hcoe]; field_simp [hm]

/-- Kernel identification $\ker(\alpha_K) = \Lambda_K$ with the full logarithmic unit lattice. -/
theorem ker_archToPicZero :
    (archToPicZero K).ker = (TauCeti.fullUnitLattice K).toAddSubgroup :=
  (ker_archToPicZero_eq_range_negUnitLogHom K).trans (range_negUnitLogHom K)

/-- Image characterization $\mathrm{im}(\alpha_K) = \ker(\pi_{\mathrm{Cl}}^0)$ at
$\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
theorem range_archToPicZero :
    (archToPicZero K).range = (ArakelovPicZero.toClassGroup (K := K)).ker := by
  ext x
  rw [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨v, rfl⟩
    rw [ArakelovPicZero.toClassGroup_apply, archToPicZero_apply_coe,
      ArakelovClassGroup.toClassGroup_mk, ArakelovDivisor.fractionalIdeal_ofInfinite, map_one,
      ofMul_one]
  · intro hx
    obtain ⟨D, hD_mk⟩ := ArakelovClassGroup.mk_surjective x.1
    have hD_deg : D.degree = 0 := by
      have hx_deg : ArakelovClassGroup.degree x.1 = 0 := x.2
      rwa [← hD_mk, ArakelovClassGroup.degree_mk] at hx_deg
    have hD_cl : ClassGroup.mk K D.fractionalIdeal = 1 := by
      rw [ArakelovPicZero.toClassGroup_apply, ← hD_mk, ArakelovClassGroup.toClassGroup_mk,
        ofMul_eq_zero] at hx
      exact hx
    obtain ⟨a, ha⟩ := ClassGroup.mk_eq_one_iff.mp hD_cl
    have ha0 : a ≠ 0 := by
      rintro rfl
      apply Units.ne_zero D.fractionalIdeal
      rw [← FractionalIdeal.coeToSubmodule_inj, FractionalIdeal.coeToSubmodule_zero, ha]
      exact Submodule.span_zero_singleton (𝓞 K)
    let f : Kˣ := Units.mk0 a ha0
    have hf_id : D.fractionalIdeal = toPrincipalIdeal (𝓞 K) K f := by
      apply Units.ext
      rw [← FractionalIdeal.coeToSubmodule_inj, coe_toPrincipalIdeal,
        FractionalIdeal.coeToSubmodule_spanSingleton, Units.val_mk0, ← ha]
    let D' : ArakelovDivisor K := D + ArakelovDivisor.principalDivisor f
    have hD'_frac : D'.fractionalIdeal = 1 := by
      rw [ArakelovDivisor.fractionalIdeal_add, hf_id,
        ArakelovDivisor.fractionalIdeal_principalDivisor, mul_inv_cancel]
    have hD'_fin : D'.finPart = 0 := by
      ext p
      have hc := ArakelovDivisor.count_fractionalIdeal D' p
      rw [hD'_frac, Units.val_one, FractionalIdeal.count_one] at hc
      simp only [Finsupp.coe_zero, Pi.zero_apply]; omega
    have hD'_eq : D' = ArakelovDivisor.ofInfinite D'.infPart := by
      conv_lhs => rw [← ArakelovDivisor.ofFinite_finPart_add_ofInfinite_infPart D']
      rw [hD'_fin, map_zero, zero_add]
    have hD'_deg : D'.degree = 0 := by
      rw [map_add, hD_deg, ArakelovDivisor.degree_principalDivisor, add_zero]
    let v : TauCeti.singleParityCheckCode ℝ (InfinitePlace K) :=
      ⟨fun w ↦ (w.mult : ℝ) * D'.infPart w, by
        rw [TauCeti.mem_singleParityCheckCode]
        have hd := hD'_deg
        rwa [hD'_eq, ArakelovDivisor.degree_ofInfinite] at hd⟩
    refine ⟨v, Subtype.ext ?_⟩
    rw [archToPicZero_apply_coe, ← hD_mk]
    have hv_div : (ArakelovDivisor.ofInfinite fun w ↦ v.val w / (w.mult : ℝ)) = D' := by
      have hfun : (fun w : InfinitePlace K ↦ v.val w / (w.mult : ℝ)) = D'.infPart :=
        funext fun w ↦ mul_div_cancel_left₀ _ InfinitePlace.mult_coe_ne_zero
      rw [hfun, ← hD'_eq]
    rw [hv_div, map_add, ArakelovClassGroup.mk_principalDivisor, add_zero]

/-- Exactness at $H_K$ of $\mathcal{O}_K^\times \xrightarrow{\ell_K} H_K \xrightarrow{\alpha_K}
\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
theorem exact_negUnitLogHom_archToPicZero :
    Function.Exact (negUnitLogHom K) (archToPicZero K) :=
  AddMonoidHom.exact_iff.mpr (ker_archToPicZero_eq_range_negUnitLogHom K)

/-- Exactness at $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$ of $H_K \xrightarrow{\alpha_K}
\widehat{\mathrm{Pic}}^0(\mathcal{O}_K) \xrightarrow{\pi_{\mathrm{Cl}}^0}
\mathrm{Cl}(\mathcal{O}_K)$. -/
theorem exact_archToPicZero_toClassGroup :
    Function.Exact (archToPicZero K) (ArakelovPicZero.toClassGroup (K := K)) :=
  AddMonoidHom.exact_iff.mpr (range_archToPicZero K).symm

/-- Corestriction of $\alpha_K : H_K \to \widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$ onto its image
subgroup $\ker(\pi_{\mathrm{Cl}}^0)$. -/
noncomputable def archToKerToClassGroup :
    TauCeti.singleParityCheckCode ℝ (InfinitePlace K) →+
      (ArakelovPicZero.toClassGroup (K := K)).ker :=
  (archToPicZero K).codRestrict (ArakelovPicZero.toClassGroup (K := K)).ker fun v ↦ by
    rw [← range_archToPicZero K]; exact ⟨v, rfl⟩

/-- Coercing `archToKerToClassGroup K v` to `ArakelovPicZero K` gives `archToPicZero K v`. -/
@[simp, grind =]
lemma archToKerToClassGroup_apply_coe (v : TauCeti.singleParityCheckCode ℝ (InfinitePlace K)) :
    (archToKerToClassGroup K v : ArakelovPicZero K) = archToPicZero K v := rfl

/-- Surjectivity of `archToKerToClassGroup K`. -/
theorem archToKerToClassGroup_surjective :
    Function.Surjective (archToKerToClassGroup K) := fun ⟨x, hx⟩ ↦ by
  rw [← range_archToPicZero K] at hx
  obtain ⟨v, rfl⟩ := hx
  exact ⟨v, rfl⟩

/-- Kernel identity for `archToKerToClassGroup K`. -/
theorem ker_archToKerToClassGroup :
    (TauCeti.fullUnitLattice K).toAddSubgroup = (archToKerToClassGroup K).ker := by
  ext v
  rw [← ker_archToPicZero K, AddMonoidHom.mem_ker, AddMonoidHom.mem_ker]
  exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

/-- The canonical isomorphism of abelian groups $H_K / \Lambda_K \xrightarrow{\sim}
\ker(\pi_{\mathrm{Cl}}^0 : \widehat{\mathrm{Pic}}^0(\mathcal{O}_K) \to \mathrm{Cl}(\mathcal{O}_K))$
induced by $\alpha_K$. -/
noncomputable def unitTorusAddEquivKerToClassGroup :
    (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) ⧸
      (TauCeti.fullUnitLattice K).toAddSubgroup) ≃+
      (ArakelovPicZero.toClassGroup (K := K)).ker :=
  QuotientAddGroup.liftEquiv (TauCeti.fullUnitLattice K).toAddSubgroup
    (archToKerToClassGroup_surjective K) (ker_archToKerToClassGroup K)

/-- On a coset `QuotientAddGroup.mk v`, `unitTorusAddEquivKerToClassGroup K` coincides with
`archToPicZero K v`. -/
@[simp, grind =]
lemma unitTorusAddEquivKerToClassGroup_mk
    (v : TauCeti.singleParityCheckCode ℝ (InfinitePlace K)) :
    (unitTorusAddEquivKerToClassGroup K (QuotientAddGroup.mk v) : ArakelovPicZero K) =
      archToPicZero K v := by
  rw [unitTorusAddEquivKerToClassGroup, QuotientAddGroup.liftEquiv_mk,
    archToKerToClassGroup_apply_coe]

/-- Compactness of the archimedean unit torus $H_K / \Lambda_K$, by Dirichlet's full unit-lattice
theorem (`TauCeti.isZLattice_fullUnitLattice`). -/
noncomputable instance instCompactSpaceUnitTorus :
    CompactSpace
      (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) ⧸
        (TauCeti.fullUnitLattice K).toAddSubgroup) :=
  Submodule.instCompactSpaceQuotientToAddSubgroup (TauCeti.fullUnitLattice K)

/-- Hausdorff separation of the archimedean unit torus $H_K / \Lambda_K$, since $\Lambda_K$ is a
discrete (hence closed) subgroup of $H_K$. -/
instance instT2SpaceUnitTorus :
    T2Space
      (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) ⧸
        (TauCeti.fullUnitLattice K).toAddSubgroup) := by
  have : DiscreteTopology (TauCeti.fullUnitLattice K).toAddSubgroup :=
    TauCeti.discreteTopology_fullUnitLattice K
  have : IsClosed ((TauCeti.fullUnitLattice K).toAddSubgroup :
      Set (TauCeti.singleParityCheckCode ℝ (InfinitePlace K))) :=
    (TauCeti.fullUnitLattice K).toAddSubgroup.isClosed_of_discreteTopology
  infer_instance

/-- Continuity of `unitTorusAddEquivKerToClassGroup K`. -/
theorem continuous_unitTorusAddEquivKerToClassGroup :
    Continuous (unitTorusAddEquivKerToClassGroup K) := by
  refine (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.mpr ?_
  have heq : (unitTorusAddEquivKerToClassGroup K ∘ QuotientAddGroup.mk) =
      archToKerToClassGroup K :=
    funext fun v ↦ Subtype.ext (unitTorusAddEquivKerToClassGroup_mk K v)
  rw [heq]
  exact (continuous_archToPicZero K).subtype_mk _

/-- Topological group isomorphism between the compact archimedean unit torus $H_K / \Lambda_K$ and
the open subgroup $\ker(\pi_{\mathrm{Cl}}^0) \subseteq \widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
noncomputable def unitTorusContinuousAddEquivKerToClassGroup :
    (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) ⧸
      (TauCeti.fullUnitLattice K).toAddSubgroup) ≃ₜ+
      (ArakelovPicZero.toClassGroup (K := K)).ker :=
  { unitTorusAddEquivKerToClassGroup K with
    continuous_toFun := continuous_unitTorusAddEquivKerToClassGroup K
    continuous_invFun := ((continuous_unitTorusAddEquivKerToClassGroup K).homeoOfEquivCompactToT2
      (f := (unitTorusAddEquivKerToClassGroup K).toEquiv)).symm.continuous }

/-- The underlying additive equivalence of `unitTorusContinuousAddEquivKerToClassGroup K` is
`unitTorusAddEquivKerToClassGroup K`. -/
@[simp, grind =]
lemma coe_unitTorusContinuousAddEquivKerToClassGroup :
    (unitTorusContinuousAddEquivKerToClassGroup K :
      (TauCeti.singleParityCheckCode ℝ (InfinitePlace K) ⧸
        (TauCeti.fullUnitLattice K).toAddSubgroup) ≃+
        (ArakelovPicZero.toClassGroup (K := K)).ker) =
      unitTorusAddEquivKerToClassGroup K := rfl

/-- Evaluation formula for `unitTorusContinuousAddEquivKerToClassGroup K`. -/
@[simp, grind =]
lemma unitTorusContinuousAddEquivKerToClassGroup_apply
    (q : TauCeti.singleParityCheckCode ℝ (InfinitePlace K) ⧸
      (TauCeti.fullUnitLattice K).toAddSubgroup) :
    unitTorusContinuousAddEquivKerToClassGroup K q =
      unitTorusAddEquivKerToClassGroup K q := rfl

/-- Evaluation formula for the inverse `(unitTorusContinuousAddEquivKerToClassGroup K).symm`. -/
@[simp, grind =]
lemma unitTorusContinuousAddEquivKerToClassGroup_symm_apply
    (x : (ArakelovPicZero.toClassGroup (K := K)).ker) :
    (unitTorusContinuousAddEquivKerToClassGroup K).symm x =
      (unitTorusAddEquivKerToClassGroup K).symm x := rfl

/-- Hausdorff separation of the degree-zero Arakelov class group
$\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$. -/
instance instT2SpaceArakelovPicZero : T2Space (ArakelovPicZero K) :=
  inferInstanceAs (T2Space (Subtype (· ∈ ArakelovPicZero K)))

/-- Compactness of the degree-zero Arakelov class group $\widehat{\mathrm{Pic}}^0(\mathcal{O}_K)$:
it is covered by finitely many cosets (indexed by the finite ideal class group
`ClassGroup (𝓞 K)`) of the compact subgroup $\ker(\pi_{\mathrm{Cl}}^0) \cong H_K / \Lambda_K$. -/
noncomputable instance instCompactSpaceArakelovPicZero : CompactSpace (ArakelovPicZero K) := by
  classical
  have hK_compact : IsCompact ((ArakelovPicZero.toClassGroup (K := K)).ker :
      Set (ArakelovPicZero K)) := by
    have hrange : ((ArakelovPicZero.toClassGroup (K := K)).ker : Set (ArakelovPicZero K)) =
        Set.range (Subtype.val ∘ unitTorusAddEquivKerToClassGroup K) := by
      ext x
      constructor
      · intro hx
        exact ⟨(unitTorusAddEquivKerToClassGroup K).symm ⟨x, hx⟩, by simp⟩
      · rintro ⟨q, rfl⟩
        exact (unitTorusAddEquivKerToClassGroup K q).2
    rw [hrange]
    exact isCompact_range (continuous_subtype_val.comp
      (continuous_unitTorusAddEquivKerToClassGroup K))
  choose rep hrep using ArakelovPicZero.toClassGroup_surjective (K := K)
  have huniv : (Set.univ : Set (ArakelovPicZero K)) =
      ⋃ c : Additive (ClassGroup (𝓞 K)),
        (fun y ↦ rep c + y) '' ((ArakelovPicZero.toClassGroup (K := K)).ker :
          Set (ArakelovPicZero K)) := by
    ext x
    simp only [Set.mem_univ, Set.mem_iUnion, Set.mem_image, SetLike.mem_coe, AddMonoidHom.mem_ker,
      true_iff]
    refine ⟨ArakelovPicZero.toClassGroup x, -rep (ArakelovPicZero.toClassGroup x) + x, ?_,
      by abel⟩
    rw [map_add, map_neg, hrep, neg_add_cancel]
  refine ⟨?_⟩
  rw [huniv]
  exact isCompact_iUnion fun _ ↦ hK_compact.image (continuous_const.add continuous_id)

end ExactSequenceAndCompactness

section Rationals

/-- Over $K = \mathbb{Q}$, the degree-zero Arakelov class group
$\widehat{\mathrm{Pic}}^0(\mathbb{Z})$ is a subsingleton: Minkowski's threshold vanishes since
$\Delta_{\mathbb{Q}} = 1$ and $r_2 = 0$, forcing every degree-zero Arakelov divisor on
$\mathbb{Q}$ to be principal. -/
instance instSubsingletonArakelovPicZeroRat : Subsingleton (ArakelovPicZero ℚ) := by
  refine ⟨fun x y ↦ ?_⟩
  suffices h0 : ∀ z : ArakelovPicZero ℚ, z = 0 by rw [h0 x, h0 y]
  rintro ⟨z, hz⟩
  obtain ⟨D, rfl⟩ := ArakelovClassGroup.mk_surjective z
  rw [ArakelovPicZero.mem_arakelovPicZero, ArakelovClassGroup.degree_mk] at hz
  have hmink :
      (1 / 2 : ℝ) * Real.log |(NumberField.discr ℚ : ℝ)| +
        (InfinitePlace.nrComplexPlaces ℚ : ℝ) * Real.log (2 / Real.pi) ≤ D.degree := by
    simp [hz]
  obtain ⟨f, hf⟩ := ArakelovDivisor.exists_unit_mem_globalSections_of_le_degree hmink
  have hD_eq : D = ArakelovDivisor.principalDivisor f⁻¹ := by
    rw [ArakelovDivisor.principalDivisor_inv]
    exact ArakelovDivisor.eq_neg_principalDivisor_of_degree_eq_zero hz hf
  ext
  change ArakelovClassGroup.mk D = 0
  rw [hD_eq, ArakelovClassGroup.mk_principalDivisor]

/-- Over $K = \mathbb{Q}$, the degree-zero Arakelov class group
$\widehat{\mathrm{Pic}}^0(\mathbb{Z})$ is trivial (`Unique`). -/
noncomputable instance instUniqueArakelovPicZeroRat : Unique (ArakelovPicZero ℚ) where
  default := 0
  uniq x := Subsingleton.elim x 0

/-- Over $K = \mathbb{Q}$, the Arakelov degree induces a canonical isomorphism of abelian groups
$\widehat{\deg} : \widehat{\mathrm{Pic}}(\mathbb{Z}) \xrightarrow{\sim} \mathbb{R}$, with explicit
inverse $t \mapsto [(0, w \mapsto t)]$. -/
noncomputable def arakelovClassGroupRatAddEquivReal : ArakelovClassGroup ℚ ≃+ ℝ where
  toFun := ArakelovClassGroup.degree (K := ℚ)
  invFun t := ArakelovClassGroup.mk (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ t)
  left_inv x := by
    have hdeg : ArakelovClassGroup.degree
        (ArakelovClassGroup.mk (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ x.degree) -
          x) = 0 := by
      rw [map_sub, ArakelovClassGroup.degree_mk, ArakelovDivisor.degree_ofInfinite,
        ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Module.finrank_self,
        Nat.cast_one, one_mul, sub_self]
    have h0 : (⟨_, hdeg⟩ : ArakelovPicZero ℚ) = 0 := Subsingleton.elim _ _
    exact sub_eq_zero.mp (congrArg Subtype.val h0)
  right_inv t := by
    rw [ArakelovClassGroup.degree_mk, ArakelovDivisor.degree_ofInfinite, ← Finset.sum_mul,
      ← Nat.cast_sum, InfinitePlace.sum_mult_eq, Module.finrank_self, Nat.cast_one, one_mul]
  map_add' := map_add _

/-- The forward map of `arakelovClassGroupRatAddEquivReal` is `ArakelovClassGroup.degree`. -/
@[simp, grind =]
lemma arakelovClassGroupRatAddEquivReal_apply (x : ArakelovClassGroup ℚ) :
    arakelovClassGroupRatAddEquivReal x = ArakelovClassGroup.degree x := rfl

/-- The inverse map of `arakelovClassGroupRatAddEquivReal` sends `t` to the class of
`ofInfinite fun _ ↦ t`. -/
@[simp, grind =]
lemma arakelovClassGroupRatAddEquivReal_symm_apply (t : ℝ) :
    arakelovClassGroupRatAddEquivReal.symm t =
      ArakelovClassGroup.mk (ArakelovDivisor.ofInfinite fun _ : InfinitePlace ℚ ↦ t) := rfl

/-- The Arakelov degree of `arakelovClassGroupRatAddEquivReal.symm t` equals `t`. -/
lemma arakelovClassGroupRatAddEquivReal_symm_degree (t : ℝ) :
    ArakelovClassGroup.degree (arakelovClassGroupRatAddEquivReal.symm t) = t :=
  arakelovClassGroupRatAddEquivReal.apply_symm_apply t

end Rationals

end NumberField
