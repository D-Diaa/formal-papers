module

public import PaperLib.RingTheory.OreLocalization.IntermediateOverring.BaseChange

/-!
# Intermediate Overrings, Conductor Dominance, Dual Bases, and HNP Inheritance

This module develops Goodearl's conductor dominance and dual-basis theory for right hereditary,
right Noetherian Ore domains inside their Goldie division ring `GoldieQuotient`, and proves that
every intermediate subring $T \le Q(R)$ containing $\iota(R)$ is an HNP left Ore domain with
`GoldieQuotient T ≃+* GoldieQuotient R`.

## Main declarations

- `projective_supMulRightSubmodule`, `apply_eq_mul_of_mem_supMulRightSubmodule`,
  `exists_eq_mul_add_of_conductorRightIdeal_le`, `mem_subring_of_conductorRightIdeal_le`,
  `exists_dualBasis_conductorRightIdeal`: projectivity of $\iota(R) + t \iota(R)$, conductor
  dominance, and dual bases in `GoldieQuotient R`.
- `mapSubringRightIdeal_conductorRightIdeal`, `exists_dualBasis_sum_of_mem_subring`,
  `mapSubringRightIdeal_comapSubringRightIdeal`, `comapSubringRightIdealOrderEmbedding`:
  conductor extension, dual-basis decomposition in $T$, and the right-ideal contraction order
  embedding.
- `isRightNoetherianRing_of_range_subset`, `isRightHereditaryRing_of_range_subset`,
  `isHNPRing_of_range_subset`, `isLeftOreDomain_of_range_subset`, `oreSetSubringGoldieQuotient`,
  `goldieQuotientSubringEquiv`: HNP and left Ore domain inheritance on $T$ and
  $Q(T) \simeq+* Q(R)$.
-/

@[expose] public section

open scoped nonZeroDivisors

section IntermediateSubringsAndHNP
variable {R : Type*} [Ring R] [IsDomain R] [OreLocalization.OreSet R⁰]

/-- Over a right hereditary Ore domain $R$, `GoldieQuotient.supMulRightSubmodule R t`
($\iota(R) + t \iota(R)$) is projective as a right $R$-module for every $t \in Q(R)$. -/
theorem projective_supMulRightSubmodule (hHer : IsRightHereditaryRing R) (t : GoldieQuotient R) :
    Module.Projective Rᵐᵒᵖ (GoldieQuotient.supMulRightSubmodule R t) := by
  induction t using OreLocalization.ind with | _ r s =>
  have hs0 : (OreLocalization.numeratorRingHom (s : R) : GoldieQuotient R) ≠ 0 :=
    GoldieQuotient.numeratorRingHom_coe_ne_zero s
  have hmem : ∀ x ∈ GoldieQuotient.supMulRightSubmodule R (r /ₒ s),
      (OreLocalization.numeratorRingHom (s : R) : GoldieQuotient R) * x ∈
        GoldieQuotient.ringSubmodule R := by
    rintro _ hx; rw [GoldieQuotient.supMulRightSubmodule_def] at hx
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    rw [GoldieQuotient.mem_ringSubmodule_iff] at hu ⊢
    rcases hu with ⟨a, rfl⟩; rcases hv with ⟨b, rfl⟩; refine ⟨(s : R) * a + r * b, ?_⟩
    rw [GoldieQuotient.mulRightLinearMap_apply, map_add, map_mul, map_mul, mul_add, ← mul_assoc,
      GoldieQuotient.numeratorRingHom_mul_oreDiv]
  let eR : R ≃ₗ[Rᵐᵒᵖ] GoldieQuotient.ringSubmodule R := LinearEquiv.ofBijective
      ((GoldieQuotient.rightLinearMap R).codRestrict (GoldieQuotient.ringSubmodule R)
        fun a ↦ GoldieQuotient.mem_ringSubmodule_iff.mpr ⟨a, rfl⟩)
      ⟨fun _ _ h ↦ GoldieQuotient.numeratorRingHom_injective (congr_arg Subtype.val h),
        fun ⟨_, hy⟩ ↦
          let ⟨a, ha⟩ := GoldieQuotient.mem_ringSubmodule_iff.mp hy; ⟨a, Subtype.ext ha⟩⟩
  let g : GoldieQuotient.supMulRightSubmodule R (r /ₒ s) →ₗ[Rᵐᵒᵖ]
      GoldieQuotient.ringSubmodule R :=
    { toFun := fun x ↦ ⟨OreLocalization.numeratorRingHom (s : R) * x.1, hmem x.1 x.2⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ x.1 y.1)
      map_smul' := fun c x ↦ by
        induction c using MulOpposite.rec' with | h c =>
        exact Subtype.ext (mul_assoc (OreLocalization.numeratorRingHom (s : R)) x.1
          (OreLocalization.numeratorRingHom c)).symm }
  let f := eR.symm.toLinearMap.comp g
  have hf_inj : Function.Injective f := fun x y hxy ↦
    Subtype.ext (mul_left_cancel₀ hs0 (congr_arg Subtype.val (eR.symm.injective hxy)))
  have : Module.Projective Rᵐᵒᵖ (LinearMap.range f) := isRightHereditaryRing_iff.mp hHer _
  exact Module.Projective.of_equiv (LinearEquiv.ofInjective f hf_inj).symm

/-- Over a right Noetherian Ore domain $R$, every right $R$-linear map
$\beta : \iota(R) + t \iota(R) \to_R Q(R)$ satisfies $\beta(t) = \beta(1)\, t$. -/
theorem apply_eq_mul_of_mem_supMulRightSubmodule [IsNoetherian Rᵐᵒᵖ R] (t : GoldieQuotient R)
    (β : GoldieQuotient.supMulRightSubmodule R t →ₗ[Rᵐᵒᵖ] GoldieQuotient R) :
    β ⟨t, GoldieQuotient.self_mem_supMulRightSubmodule t⟩ =
      β ⟨1, GoldieQuotient.one_mem_supMulRightSubmodule t⟩ * t := by
  obtain ⟨c, hc_mem, hc_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (conductorRightIdeal_ne_bot t)
  rw [mem_conductorRightIdeal_iff, GoldieQuotient.mem_ringSubmodule_iff] at hc_mem
  rcases hc_mem with ⟨d, hd⟩
  have hc0 : (OreLocalization.numeratorRingHom c : GoldieQuotient R) ≠ 0 :=
    GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hc_ne
  have hrel : MulOpposite.op c •
      (⟨t, GoldieQuotient.self_mem_supMulRightSubmodule t⟩ :
        GoldieQuotient.supMulRightSubmodule R t) =
      MulOpposite.op d • ⟨1, GoldieQuotient.one_mem_supMulRightSubmodule t⟩ :=
    Subtype.ext <| by rw [Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower,
      op_smul_goldieQuotient, op_smul_goldieQuotient, one_mul, hd]
  apply mul_right_cancel₀ hc0; have hβ := congr_arg β hrel
  rw [map_smul, map_smul, op_smul_goldieQuotient, op_smul_goldieQuotient] at hβ
  rwa [mul_assoc, ← hd]

/-- **Goodearl's conductor dominance lemma**: over a right hereditary, right Noetherian Ore domain
$R$, if $I_R(t) \le I_R(q)$ then $q = \iota(a) t + \iota(b)$ for some $a, b \in R$. -/
theorem exists_eq_mul_add_of_conductorRightIdeal_le [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) {t q : GoldieQuotient R}
    (hle : conductorRightIdeal R t ≤ conductorRightIdeal R q) :
    ∃ a b : R,
      q = OreLocalization.numeratorRingHom a * t + OreLocalization.numeratorRingHom b := by
  have := projective_supMulRightSubmodule hHer t
  let Qt := (GoldieQuotient.ringSubmodule R).comap (GoldieQuotient.supMulRightSubmodule R t).subtype
  let Qq := (GoldieQuotient.ringSubmodule R).comap (GoldieQuotient.supMulRightSubmodule R q).subtype
  let α : GoldieQuotient.supMulRightSubmodule R t →ₗ[Rᵐᵒᵖ]
      GoldieQuotient.supMulRightSubmodule R q ⧸ Qq :=
    (quotientSupSpanSingletonEquivQuotientConductor R q).symm.toLinearMap.comp
      ((Submodule.factor hle).comp
        ((quotientSupSpanSingletonEquivQuotientConductor R t).toLinearMap.comp Qt.mkQ))
  obtain ⟨β₀, hβ₀⟩ := Module.projective_lifting_property Qq.mkQ α (Submodule.mkQ_surjective Qq)
  have h1 := GoldieQuotient.one_mem_supMulRightSubmodule t
  have ht : t * OreLocalization.numeratorRingHom 1 ∈ GoldieQuotient.supMulRightSubmodule R t := by
    rw [GoldieQuotient.supMulRightSubmodule_def]; exact Submodule.mem_sup_right ⟨1, rfl⟩
  have hq : q * OreLocalization.numeratorRingHom 1 ∈ GoldieQuotient.supMulRightSubmodule R q := by
    rw [GoldieQuotient.supMulRightSubmodule_def]; exact Submodule.mem_sup_right ⟨1, rfl⟩
  have hβ1 : Qq.mkQ (β₀ ⟨1, h1⟩) = 0 := by
    have hmk0 : Submodule.Quotient.mk (p := Qt) ⟨1, h1⟩ = 0 := by
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype,
        GoldieQuotient.mem_ringSubmodule_iff]
      exact ⟨1, map_one OreLocalization.numeratorRingHom⟩
    refine (DFunLike.congr_fun hβ₀ ⟨1, h1⟩).trans ?_
    dsimp only [α, Qt, Qq, LinearMap.comp_apply, Submodule.mkQ_apply]
    rw [hmk0, map_zero, map_zero, map_zero]
  rcases GoldieQuotient.mem_ringSubmodule_iff.mp ((Submodule.Quotient.mk_eq_zero Qq).mp hβ1) with
    ⟨a, ha⟩
  have hβt : Qq.mkQ (β₀ ⟨t * OreLocalization.numeratorRingHom 1, ht⟩) =
      Submodule.Quotient.mk ⟨q * OreLocalization.numeratorRingHom 1, hq⟩ := by
    refine (DFunLike.congr_fun hβ₀ ⟨_, ht⟩).trans ?_
    dsimp only [α, Qt, Qq, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Submodule.mkQ_apply]
    rw [quotientSupSpanSingletonEquivQuotientConductor_mk]
    exact quotientSupSpanSingletonEquivQuotientConductor_symm_mk R q 1
  rcases GoldieQuotient.mem_ringSubmodule_iff.mp ((Submodule.Quotient.eq Qq).mp hβt) with ⟨b, hb⟩
  have hmul := apply_eq_mul_of_mem_supMulRightSubmodule t
    ((GoldieQuotient.supMulRightSubmodule R q).subtype.comp β₀)
  have hbt0 : (⟨t * OreLocalization.numeratorRingHom 1, ht⟩ :
      GoldieQuotient.supMulRightSubmodule R t) =
      ⟨t, GoldieQuotient.self_mem_supMulRightSubmodule t⟩ :=
    Subtype.ext ((congr_arg (t * ·) (map_one OreLocalization.numeratorRingHom)).trans (mul_one t))
  have hbt : (β₀ ⟨t * OreLocalization.numeratorRingHom 1, ht⟩).1 =
      OreLocalization.numeratorRingHom a * t := by
    rw [hbt0, ← Submodule.coe_subtype, ← LinearMap.comp_apply, hmul]
    exact congr_arg (· * t) ha.symm
  rw [map_sub, Submodule.coe_subtype, hbt] at hb; dsimp only at hb; rw [map_one, mul_one] at hb
  exact ⟨a, -b, by rw [map_neg, ← sub_eq_add_neg, hb, sub_sub_cancel]⟩

/-- Over a right hereditary, right Noetherian Ore domain $R$, any intermediate subring $T \le Q(R)$
containing $\iota(R)$ and $t$ also contains every $q \in Q(R)$ with $I_R(t) \le I_R(q)$. -/
theorem mem_subring_of_conductorRightIdeal_le [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) {T : Subring (GoldieQuotient R)}
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {t q : GoldieQuotient R} (ht : t ∈ T)
    (hle : conductorRightIdeal R t ≤ conductorRightIdeal R q) : q ∈ T := by
  obtain ⟨a, b, rfl⟩ := exists_eq_mul_add_of_conductorRightIdeal_le hHer hle
  exact T.add_mem (T.mul_mem (hRT ⟨a, rfl⟩) ht) (hRT ⟨b, rfl⟩)

/-- **Dual basis in `GoldieQuotient R`**: over a right Noetherian Ore domain $R$, every nonzero
projective right ideal $J \le R_R$ admits a finite subset $s \subseteq J$ and $q : J \to Q(R)$ with
$J \le I_R(q_i)$ for all $i \in J$ and $\sum_{i \in s} \iota(i) q_i = 1$. -/
theorem exists_dualBasis_conductorRightIdeal [IsNoetherian Rᵐᵒᵖ R]
    (J : Submodule Rᵐᵒᵖ R) [Module.Projective Rᵐᵒᵖ J] (hJ : J ≠ ⊥) :
    ∃ (s : Finset J) (q : J → GoldieQuotient R),
      (∀ i : J, J ≤ conductorRightIdeal R (q i)) ∧
      (∑ i ∈ s, OreLocalization.numeratorRingHom (i : R) * q i) = 1 := by
  obtain ⟨b, hbJ, hb⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  let π : (J →₀ Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] J := Finsupp.linearCombination Rᵐᵒᵖ id
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id
    (Finsupp.linearCombination_id_surjective Rᵐᵒᵖ J)
  let bJ : J := ⟨b, hbJ⟩; have hb_eq : π (σ bJ) = bJ := DFunLike.congr_fun hσ bJ
  let fi : J → (J →ₗ[Rᵐᵒᵖ] R) := fun i ↦
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).symm.toLinearMap.comp (Finsupp.lapply i ∘ₗ σ)
  have hb_sum : b = ∑ i ∈ (σ bJ).support, (i : R) * fi i bJ := by
    simpa [π, bJ, fi, Finsupp.linearCombination_apply, Finsupp.sum, MulOpposite.smul_eq_mul_unop]
      using congr_arg Subtype.val hb_eq.symm
  have hιb : (OreLocalization.numeratorRingHom b : GoldieQuotient R) ≠ 0 :=
    GoldieQuotient.numeratorRingHom_eq_zero_iff.not.mpr hb
  refine ⟨(σ bJ).support, fun i ↦ dualQuotientElem (fi i) bJ,
    fun i ↦ le_conductorRightIdeal_dualQuotientElem (fi i) bJ hb, mul_right_cancel₀ hιb ?_⟩
  rw [Finset.sum_mul, one_mul]; nth_rw 2 [hb_sum]; rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_assoc, rightHom_eq_mul_of_right_ore
    exists_right_ore_of_isRightNoetherianDomain (fi i) bJ hb bJ, map_mul]

/-- Over a right hereditary, right Noetherian Ore domain $R$, for every $t \in T$ the conductor
right ideal $I_R(t)$ extends to $I_R(t) T = T$. -/
theorem mapSubringRightIdeal_conductorRightIdeal [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    {t : GoldieQuotient R} (ht : t ∈ T) :
    mapSubringRightIdeal T hRT (conductorRightIdeal R t) = ⊤ := by
  have : Module.Projective Rᵐᵒᵖ (conductorRightIdeal R t) := isRightHereditaryRing_iff.mp hHer _
  obtain ⟨s, q, hq_le, hsum⟩ :=
    exists_dualBasis_conductorRightIdeal (conductorRightIdeal R t) (conductorRightIdeal_ne_bot t)
  rw [Submodule.eq_top_iff']; intro x
  have h1 : (1 : T) ∈ mapSubringRightIdeal T hRT (conductorRightIdeal R t) := by
    have hqT : ∀ i, q i ∈ T := fun i ↦ mem_subring_of_conductorRightIdeal_le hHer hRT ht (hq_le i)
    have hsumT : (∑ i ∈ s, subringInclusion T hRT (i : R) * ⟨q i, hqT i⟩) = 1 :=
      Subtype.ext (by simpa using hsum)
    rw [← hsumT]; exact Submodule.sum_mem _ fun i _ ↦
      (mapSubringRightIdeal T hRT (conductorRightIdeal R t)).smul_mem
        (MulOpposite.op ⟨q i, hqT i⟩) (subringInclusion_mem_mapSubringRightIdeal T hRT i.2)
  simpa using (mapSubringRightIdeal T hRT (conductorRightIdeal R t)).smul_mem
    (MulOpposite.op x) h1

/-- **Dual-basis decomposition in an intermediate subring**: over a right hereditary, right
Noetherian Ore domain $R$, every element $t$ of an intermediate subring $T \le Q(R)$ containing
$\iota(R)$ admits a finite subset $s \subseteq I_R(t)$ and maps $c : I_R(t) \to R$,
$q : I_R(t) \to T$ such that $\iota_T(c_i) = t \cdot \iota_T(i)$ for all $i \in I_R(t)$ and
$t = \sum_{i \in s} \iota_T(c_i)\, q_i$. -/
theorem exists_dualBasis_sum_of_mem_subring [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) (t : T) :
    ∃ (s : Finset (conductorRightIdeal R t.1)) (c : conductorRightIdeal R t.1 → R)
      (q : conductorRightIdeal R t.1 → T),
      (∀ i, subringInclusion T hRT (c i) = t * subringInclusion T hRT (i : R)) ∧
      t = ∑ i ∈ s, subringInclusion T hRT (c i) * q i := by
  have : Module.Projective Rᵐᵒᵖ (conductorRightIdeal R t.1) := isRightHereditaryRing_iff.mp hHer _
  obtain ⟨s, q, hq_le, hsum⟩ :=
    exists_dualBasis_conductorRightIdeal (conductorRightIdeal R t.1)
      (conductorRightIdeal_ne_bot t.1)
  have hqT : ∀ i, q i ∈ T := fun i ↦ mem_subring_of_conductorRightIdeal_le hHer hRT t.2 (hq_le i)
  choose c hc using fun i : conductorRightIdeal R t.1 ↦
    GoldieQuotient.mem_ringSubmodule_iff.mp (mem_conductorRightIdeal_iff.mp i.2)
  refine ⟨s, c, fun i ↦ ⟨q i, hqT i⟩, fun i ↦ Subtype.ext (hc i), Subtype.ext <| calc
    t.1 = t.1 * (∑ i ∈ s, OreLocalization.numeratorRingHom (i : R) * q i) := by rw [hsum, mul_one]
    _ = ∑ i ∈ s, OreLocalization.numeratorRingHom (c i) * q i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_assoc, ← hc i]
    _ = (∑ i ∈ s, subringInclusion T hRT (c i) * ⟨q i, hqT i⟩ : T).1 := by simp⟩

/-- Over a right hereditary, right Noetherian Ore domain $R$, every right ideal $J \le T_T$ of an
intermediate subring $T \le Q(R)$ is generated by its contraction: $(J \cap R) T = J$. -/
theorem mapSubringRightIdeal_comapSubringRightIdeal [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (J : Submodule Tᵐᵒᵖ T) :
    mapSubringRightIdeal T hRT (comapSubringRightIdeal T hRT J) = J := by
  refine le_antisymm ((mapSubringRightIdeal_le_iff_le_comapSubringRightIdeal T hRT).mpr le_rfl) ?_
  intro t htJ
  obtain ⟨s, c, q, hc, ht_eq⟩ := exists_dualBasis_sum_of_mem_subring hHer T hRT t
  have hcJ : ∀ i, c i ∈ comapSubringRightIdeal T hRT J := fun i ↦ by
    rw [mem_comapSubringRightIdeal_iff, hc i]
    exact J.smul_mem (MulOpposite.op (subringInclusion T hRT (i : R))) htJ
  rw [ht_eq]
  exact Submodule.sum_mem _ fun i _ ↦
    (mapSubringRightIdeal T hRT (comapSubringRightIdeal T hRT J)).smul_mem
      (MulOpposite.op (q i)) (subringInclusion_mem_mapSubringRightIdeal T hRT (hcJ i))

/-- Contraction of right ideals $J \mapsto J \cap R$ from $T$ to $R$ as an `OrderEmbedding`. -/
def comapSubringRightIdealOrderEmbedding [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    Submodule Tᵐᵒᵖ T ↪o Submodule Rᵐᵒᵖ R :=
  OrderEmbedding.ofMapLEIff (comapSubringRightIdeal T hRT) fun {J₁ J₂} ↦
    ⟨fun h ↦ by
      rw [← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT J₁,
        ← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT J₂]
      exact mapSubringRightIdeal_mono T hRT h,
    comapSubringRightIdeal_mono T hRT⟩

/-- Evaluation of `comapSubringRightIdealOrderEmbedding` at `J : Submodule Tᵐᵒᵖ T`. -/
@[simp, grind =] theorem comapSubringRightIdealOrderEmbedding_apply [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    (J : Submodule Tᵐᵒᵖ T) :
    comapSubringRightIdealOrderEmbedding hHer T hRT J = comapSubringRightIdeal T hRT J := rfl

/-- Intermediate subrings $T \le Q(R)$ containing $\iota(R)$ over a right hereditary, right
Noetherian Ore domain $R$ are right Noetherian. -/
theorem isRightNoetherianRing_of_range_subset [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    IsRightNoetherianRing T := by
  rw [isRightNoetherianRing_iff, isNoetherian_iff]
  exact (comapSubringRightIdealOrderEmbedding hHer T hRT).dual.wellFounded wellFounded_lt

/-- Intermediate subrings $T \le Q(R)$ containing $\iota(R)$ over a right hereditary, right
Noetherian Ore domain $R$ are right hereditary. -/
theorem isRightHereditaryRing_of_range_subset [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    IsRightHereditaryRing T := by
  rw [isRightHereditaryRing_iff]; intro J
  by_cases hI : comapSubringRightIdeal T hRT J = ⊥
  · have hJ : J = ⊥ := by
      rw [← mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT J, hI, mapSubringRightIdeal_bot]
    have : Subsingleton J := hJ ▸ inferInstance
    exact Module.Projective.of_equiv (LinearEquiv.ofSubsingleton (Empty →₀ Tᵐᵒᵖ) J)
  · have : Module.Projective Rᵐᵒᵖ (comapSubringRightIdeal T hRT J) :=
      isRightHereditaryRing_iff.mp hHer (comapSubringRightIdeal T hRT J)
    obtain ⟨s, q, hq_le, hsum⟩ :=
      exists_dualBasis_conductorRightIdeal (comapSubringRightIdeal T hRT J) hI
    have hqJ (i : comapSubringRightIdeal T hRT J) (t : T) (htJ : t ∈ J) : q i * t.1 ∈ T :=
      mul_mem_subring_of_mem_mapSubringRightIdeal_of_le_conductorRightIdeal hRT (hq_le i)
        ((mapSubringRightIdeal_comapSubringRightIdeal hHer T hRT J).symm ▸ htJ)
    let g₀ : comapSubringRightIdeal T hRT J → (J →ₗ[Tᵐᵒᵖ] T) := fun i ↦
      { toFun := fun t ↦ ⟨q i * t.1.1, hqJ i t.1 t.2⟩
        map_add' := fun x y ↦ Subtype.ext (mul_add (q i) x.1.1 y.1.1)
        map_smul' := fun c x ↦ by
          induction c using MulOpposite.rec' with | h c =>
          exact Subtype.ext (mul_assoc (q i) x.1.1 c.1).symm }
    let g : comapSubringRightIdeal T hRT J → (J →ₗ[Tᵐᵒᵖ] Tᵐᵒᵖ) := fun i ↦
      (MulOpposite.opLinearEquiv Tᵐᵒᵖ).toLinearMap.comp (g₀ i)
    let ιI : comapSubringRightIdeal T hRT J → J := fun i ↦ ⟨subringInclusion T hRT (i : R), i.2⟩
    let φ : J →ₗ[Tᵐᵒᵖ] (J →₀ Tᵐᵒᵖ) := ∑ i ∈ s, (Finsupp.lsingle (ιI i)).comp (g i)
    let ψ : (J →₀ Tᵐᵒᵖ) →ₗ[Tᵐᵒᵖ] J := Finsupp.linearCombination Tᵐᵒᵖ id
    refine Module.Projective.of_split φ ψ (LinearMap.ext fun t ↦ ?_)
    have hmap : ψ (φ t) = ∑ i ∈ s, g i t • ιI i := by simp [φ, ψ, map_sum]
    rw [LinearMap.comp_apply, LinearMap.id_apply, hmap]; apply Subtype.ext; apply Subtype.ext
    calc ((∑ i ∈ s, g i t • ιI i : J).1 : GoldieQuotient R)
        = ∑ i ∈ s, OreLocalization.numeratorRingHom (i : R) * (q i * t.1.1) := by
          push_cast; exact Finset.sum_congr rfl fun _ _ ↦ rfl
      _ = (∑ i ∈ s, OreLocalization.numeratorRingHom (i : R) * q i) * t.1.1 := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
      _ = t.1.1 := by rw [hsum, one_mul]

/-- Intermediate subrings $T \le Q(R)$ containing $\iota(R)$ over a right hereditary, right
Noetherian Ore domain $R$ are HNP rings (`IsHNPRing T`). -/
theorem isHNPRing_of_range_subset [IsNoetherian Rᵐᵒᵖ R]
    (hHer : IsRightHereditaryRing R) (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    IsHNPRing T := isHNPRing_iff.mpr ⟨isRightHereditaryRing_of_range_subset hHer T hRT,
    isRightNoetherianRing_of_range_subset hHer T hRT, isPrimeRing_of_isDomain⟩

/-- For any intermediate subring $T \le Q(R)$ containing $\iota(R)$ over an Ore domain $R$, $T^0$
satisfies `OreLocalization.SatisfiesLeftOre`. -/
theorem satisfiesLeftOre_subringGoldieQuotient (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    OreLocalization.SatisfiesLeftOre T⁰ := by
  rw [OreLocalization.satisfiesLeftOre_iff]; intro t₁ t₂
  have ht₂ : (t₂ : GoldieQuotient R) ≠ 0 :=
    fun h ↦ nonZeroDivisors.coe_ne_zero t₂ (Subtype.ext h)
  obtain ⟨r, s, hrs⟩ : ∃ (r : R) (s : R⁰), r /ₒ s = t₁.1 * (t₂ : GoldieQuotient R)⁻¹ := by
    induction (t₁.1 * (t₂ : GoldieQuotient R)⁻¹) using OreLocalization.ind with | _ r s =>
    exact ⟨r, s, rfl⟩
  have hs0 : (subringInclusion T hRT (s : R) : T) ≠ 0 :=
    (subringInclusion_eq_zero_iff T hRT).not.mpr (nonZeroDivisors.coe_ne_zero s)
  refine ⟨subringInclusion T hRT r,
    ⟨subringInclusion T hRT (s : R), mem_nonZeroDivisors_of_ne_zero hs0⟩, Subtype.ext ?_⟩
  rw [Subring.coe_mul, Subring.coe_mul, coe_subringInclusion, coe_subringInclusion,
    ← GoldieQuotient.numeratorRingHom_mul_oreDiv r s, hrs, ← mul_assoc, inv_mul_cancel_right₀ ht₂]

/-- Intermediate subrings $T \le Q(R)$ containing $\iota(R)$ over an Ore domain $R$ are left Ore
domains (`IsLeftOreDomain T`). -/
theorem isLeftOreDomain_of_range_subset (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    IsLeftOreDomain T := isLeftOreDomain_iff_satisfiesLeftOre_nonZeroDivisors.mpr
    (satisfiesLeftOre_subringGoldieQuotient T hRT)

/-- Canonical `OreLocalization.OreSet` structure on $T^0$ for any intermediate subring $T \le Q(R)$
containing $\iota(R)$ over an Ore domain $R$. -/
@[instance_reducible] noncomputable def oreSetSubringGoldieQuotient
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T) :
    OreLocalization.OreSet T⁰ := (isLeftOreDomain_of_range_subset T hRT).oreSetNonZeroDivisors

/-- Multiplicative homomorphism sending each regular element of $T$ to its unit in $Q(R)$. -/
noncomputable def goldieQuotientSubringUnitsHom (T : Subring (GoldieQuotient R)) :
    T⁰ →* (GoldieQuotient R)ˣ where
  toFun s := Units.mk0 (T.subtype s) fun h0 ↦ nonZeroDivisors.coe_ne_zero s (Subtype.ext h0)
  map_one' := Units.ext rfl
  map_mul' _ _ := Units.ext rfl

/-- Definitional unfolding of `goldieQuotientSubringUnitsHom`. -/
theorem goldieQuotientSubringUnitsHom_def (T : Subring (GoldieQuotient R)) (s : T⁰) :
    goldieQuotientSubringUnitsHom T s =
      Units.mk0 (T.subtype s) (fun h0 ↦ nonZeroDivisors.coe_ne_zero s (Subtype.ext h0)) := rfl

/-- Underlying element of `goldieQuotientSubringUnitsHom T s` in `GoldieQuotient R`. -/
@[simp, grind =] theorem val_goldieQuotientSubringUnitsHom (T : Subring (GoldieQuotient R))
    (s : T⁰) : (goldieQuotientSubringUnitsHom T s : GoldieQuotient R) = s := rfl

/-- Compatibility between `T.subtype` and `goldieQuotientSubringUnitsHom` on `T⁰`. -/
theorem coe_goldieQuotientSubringUnitsHom (T : Subring (GoldieQuotient R)) (s : T⁰) :
    T.subtype (s : T) = ↑(goldieQuotientSubringUnitsHom T s) := rfl

/-- Universal ring homomorphism $Q(T) \to+* Q(R)$ induced by `Subring.subtype`. -/
noncomputable def goldieQuotientSubringHom (T : Subring (GoldieQuotient R))
    [OreLocalization.OreSet T⁰] : GoldieQuotient T →+* GoldieQuotient R :=
  OreLocalization.universalHom T.subtype (goldieQuotientSubringUnitsHom T)
    (coe_goldieQuotientSubringUnitsHom T)

/-- Definitional unfolding of `goldieQuotientSubringHom`. -/
theorem goldieQuotientSubringHom_def (T : Subring (GoldieQuotient R))
    [OreLocalization.OreSet T⁰] : goldieQuotientSubringHom T =
      OreLocalization.universalHom T.subtype (goldieQuotientSubringUnitsHom T)
        (coe_goldieQuotientSubringUnitsHom T) := rfl

/-- Evaluation of `goldieQuotientSubringHom` on an Ore fraction `t₁ /ₒ t₂` in `GoldieQuotient T`. -/
@[simp, grind =] theorem goldieQuotientSubringHom_oreDiv (T : Subring (GoldieQuotient R))
    [OreLocalization.OreSet T⁰] (t₁ : T) (t₂ : T⁰) :
    goldieQuotientSubringHom T (t₁ /ₒ t₂) =
      (t₂ : GoldieQuotient R)⁻¹ * (t₁ : GoldieQuotient R) := by
  rw [goldieQuotientSubringHom_def, OreLocalization.universalHom_apply]
  exact congr_arg (· * (t₁ : GoldieQuotient R)) (inv_eq_of_mul_eq_one_left (Units.inv_mul _)).symm

/-- Bijectivity of `goldieQuotientSubringHom T` when $T$ contains $\iota(R)$. -/
theorem goldieQuotientSubringHom_bijective (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] : Function.Bijective (goldieQuotientSubringHom T) := by
  refine ⟨(goldieQuotientSubringHom T).injective, fun q ↦ ?_⟩
  induction q using OreLocalization.ind with | _ r s =>
  have hs0 : (subringInclusion T hRT (s : R) : T) ≠ 0 :=
    (subringInclusion_eq_zero_iff T hRT).not.mpr (nonZeroDivisors.coe_ne_zero s)
  refine ⟨subringInclusion T hRT r /ₒ ⟨subringInclusion T hRT (s : R),
    mem_nonZeroDivisors_of_ne_zero hs0⟩, ?_⟩
  rw [goldieQuotientSubringHom_oreDiv, coe_subringInclusion, coe_subringInclusion,
    ← GoldieQuotient.numeratorRingHom_mul_oreDiv r s,
    inv_mul_cancel_left₀ (GoldieQuotient.numeratorRingHom_coe_ne_zero s)]

/-- Canonical ring isomorphism $Q(T) \simeq+* Q(R)$ (`GoldieQuotient`) for any intermediate subring
$T \le Q(R)$ containing $\iota(R)$ over an Ore domain $R$. -/
noncomputable def goldieQuotientSubringEquiv (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] : GoldieQuotient T ≃+* GoldieQuotient R :=
  RingEquiv.ofBijective (goldieQuotientSubringHom T) (goldieQuotientSubringHom_bijective T hRT)

/-- Underlying ring homomorphism of `goldieQuotientSubringEquiv`. -/
theorem goldieQuotientSubringEquiv_def (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] :
    (goldieQuotientSubringEquiv T hRT : GoldieQuotient T →+* GoldieQuotient R) =
      goldieQuotientSubringHom T := rfl

/-- Forward evaluation of `goldieQuotientSubringEquiv` on an Ore fraction `t₁ /ₒ t₂`. -/
@[simp, grind =] theorem goldieQuotientSubringEquiv_oreDiv (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] (t₁ : T) (t₂ : T⁰) :
    goldieQuotientSubringEquiv T hRT (t₁ /ₒ t₂) =
      (t₂ : GoldieQuotient R)⁻¹ * (t₁ : GoldieQuotient R) := goldieQuotientSubringHom_oreDiv T t₁ t₂

/-- Compatibility of `goldieQuotientSubringEquiv` with `OreLocalization.numeratorRingHom`. -/
@[grind =] theorem goldieQuotientSubringEquiv_numeratorRingHom (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] (t : T) :
    goldieQuotientSubringEquiv T hRT (OreLocalization.numeratorRingHom t) =
      (t : GoldieQuotient R) := by simp [OreLocalization.numeratorRingHom_apply]

/-- Compatibility of `goldieQuotientSubringEquiv` with `subringInclusion`. -/
@[grind =] theorem goldieQuotientSubringEquiv_subringInclusion (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] (r : R) :
    goldieQuotientSubringEquiv T hRT
      (OreLocalization.numeratorRingHom (subringInclusion T hRT r)) =
      OreLocalization.numeratorRingHom r := by
  rw [goldieQuotientSubringEquiv_numeratorRingHom, coe_subringInclusion]

/-- Inverse evaluation of `goldieQuotientSubringEquiv` on `(t : GoldieQuotient R)`. -/
@[simp, grind =] theorem goldieQuotientSubringEquiv_symm_coe (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] (t : T) :
    (goldieQuotientSubringEquiv T hRT).symm (t : GoldieQuotient R) =
      OreLocalization.numeratorRingHom t := by
  apply (goldieQuotientSubringEquiv T hRT).injective; simp [OreLocalization.numeratorRingHom_apply]

/-- Inverse evaluation of `goldieQuotientSubringEquiv` on `r /ₒ (1 : R⁰)`. -/
@[simp, grind =] theorem goldieQuotientSubringEquiv_symm_oreDiv_one (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] (r : R) :
    (goldieQuotientSubringEquiv T hRT).symm (r /ₒ (1 : R⁰)) =
      subringInclusion T hRT r /ₒ (1 : T⁰) := by
  rw [← OreLocalization.numeratorRingHom_apply, ← OreLocalization.numeratorRingHom_apply,
    ← coe_subringInclusion T hRT r, goldieQuotientSubringEquiv_symm_coe]

/-- Compatibility of `(goldieQuotientSubringEquiv T hRT).symm` with `numeratorRingHom`. -/
@[grind =] theorem goldieQuotientSubringEquiv_symm_numeratorRingHom
    (T : Subring (GoldieQuotient R))
    (hRT : Set.range (OreLocalization.numeratorRingHom (R := R) (S := R⁰)) ⊆ T)
    [OreLocalization.OreSet T⁰] (r : R) :
    (goldieQuotientSubringEquiv T hRT).symm (OreLocalization.numeratorRingHom r) =
      OreLocalization.numeratorRingHom (subringInclusion T hRT r) := by
  rw [← coe_subringInclusion T hRT r, goldieQuotientSubringEquiv_symm_coe]
end IntermediateSubringsAndHNP
