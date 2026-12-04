module

public import PaperLib.RepresentationTheory.PadicGroups.SatakeHecke.OrbitalMinorBounds

/-!
# Unipotent Semidirect Decomposition and Cartan Orbital Coset Counts

For a discrete valuation ring `𝒪` with finite residue field of cardinality `q ≥ 2`, fraction field
`F`, and uniformizer `ϖ`, this module constructs the block-unipotent semidirect coset equivalence
`(N_m(F) ⧸ N_m(𝒪)) × (F ⧸ 𝒪)^m ≃ N_{m+1}(F) ⧸ N_{m+1}(𝒪)`, computes the lattice coset index
`|{r ∈ (F ⧸ 𝒪)^m | A r ∈ 𝒪^m}| = q ^ (∑ i, ν_i)` for `A ∈ K_m ϖ^ν K_m` (`ν ≥ 0`), and proves that
the diagonal Cartan orbital fiber `𝒪_λ(ϖ^λ)` has exact cardinality `q ^ τ(λ)` for every antitone
coweight `λ : Fin n → ℤ` under standard Lean axioms.

## Main declarations

* `SphericalHecke.intAddSubgroup`, `SphericalHecke.integralCosetVecSet`,
  `SphericalHecke.natCard_integralCosetVecSet_of_mem_doubleCoset`
* `SphericalHecke.blockUnipMat`, `SphericalHecke.blockUnipElem`,
  `SphericalHecke.coe_blockUnipElem`, `SphericalHecke.unipStepEquiv`
* `SphericalHecke.natCard_unipotentOrbitalSet_cartan`
* `SphericalHecke.padicTwo_cartan_orbital_card`,
  `SphericalHecke.padicThree_cartan_orbital_card`
-/

@[expose] public section

noncomputable section

open Finset Pointwise

namespace SphericalHecke

/-- Additive subgroup `𝒪 ⊆ F` viewed inside the fraction field `F`. -/
def intAddSubgroup (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F] :
    AddSubgroup F :=
  (RingHom.range (algebraMap 𝒪 F)).toAddSubgroup

private def scaledIntSet {𝒪 F : Type*} [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (d : ℕ) :
    Set (F ⧸ intAddSubgroup 𝒪 F) :=
  {r | (uniformizerUnit F hϖ : F) ^ d * Quotient.out r ∈ Set.range (algebraMap 𝒪 F)}

private theorem natCard_scaledIntSet {𝒪 F : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) (d : ℕ) :
    Nat.card (scaledIntSet (𝒪 := 𝒪) (F := F) hϖ d) = residueCard 𝒪 ^ d := by
  let wF : F := (uniformizerUnit F hϖ : F) ^ d
  have hwF_ne : wF ≠ 0 := pow_ne_zero d (Units.ne_zero (uniformizerUnit F hϖ))
  have hmem_mk : ∀ y : F,
      (QuotientAddGroup.mk y : F ⧸ intAddSubgroup 𝒪 F) ∈ scaledIntSet (𝒪 := 𝒪) (F := F) hϖ d ↔
        wF * y ∈ Set.range (algebraMap 𝒪 F) := by
    intro y
    let r : F ⧸ intAddSubgroup 𝒪 F := QuotientAddGroup.mk y
    have hdiff : -(Quotient.out r) + y ∈ Set.range (algebraMap 𝒪 F) :=
      QuotientAddGroup.eq.mp (Quotient.out_eq r)
    obtain ⟨c, hc⟩ := hdiff
    have hy_eq : y = Quotient.out r + algebraMap 𝒪 F c := by linear_combination -hc
    change wF * Quotient.out r ∈ Set.range (algebraMap 𝒪 F) ↔
      wF * y ∈ Set.range (algebraMap 𝒪 F)
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a + ϖ ^ d * c, ?_⟩
      rw [hy_eq, mul_add, ← ha, map_add, map_mul, map_pow]
      simp [wF, val_uniformizerUnit]
    · rintro ⟨a, ha⟩
      refine ⟨a - ϖ ^ d * c, ?_⟩
      have h1 : wF * Quotient.out r = wF * y - wF * algebraMap 𝒪 F c := by
        rw [hy_eq]
        ring
      rw [h1, ← ha, map_sub, map_mul, map_pow]
      simp [wF, val_uniformizerUnit]
  let φ : (𝒪 ⧸ Ideal.span {ϖ ^ d}) → scaledIntSet (𝒪 := 𝒪) (F := F) hϖ d := fun z ↦
    ⟨QuotientAddGroup.mk (wF⁻¹ * algebraMap 𝒪 F (Quotient.out z)), by
      rw [hmem_mk, ← mul_assoc, mul_inv_cancel₀ hwF_ne, one_mul]
      exact ⟨Quotient.out z, rfl⟩⟩
  have hbij : Function.Bijective φ := by
    constructor
    · intro z₁ z₂ h
      have hq := QuotientAddGroup.eq.mp (congrArg Subtype.val h)
      obtain ⟨c, hc⟩ := hq
      have hmul : algebraMap 𝒪 F (Quotient.out z₂ - Quotient.out z₁) =
          algebraMap 𝒪 F (ϖ ^ d * c) := by
        have h1 : wF * (-(wF⁻¹ * algebraMap 𝒪 F (Quotient.out z₁)) +
            wF⁻¹ * algebraMap 𝒪 F (Quotient.out z₂)) = wF * algebraMap 𝒪 F c := by
          rw [← hc]
        have h2 : wF * (-(wF⁻¹ * algebraMap 𝒪 F (Quotient.out z₁)) +
            wF⁻¹ * algebraMap 𝒪 F (Quotient.out z₂)) =
            algebraMap 𝒪 F (Quotient.out z₂) - algebraMap 𝒪 F (Quotient.out z₁) := by
          field_simp [hwF_ne]
          ring
        rw [h2] at h1
        rw [map_sub, h1, map_mul, map_pow]
        simp [wF, val_uniformizerUnit]
      have hinj := IsFractionRing.injective 𝒪 F hmul
      rw [← Quotient.out_eq z₁, ← Quotient.out_eq z₂]
      apply Ideal.Quotient.eq.mpr
      rw [Ideal.mem_span_singleton]
      exact ⟨-c, by linear_combination -hinj⟩
    · rintro ⟨r, hr⟩
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective r
      obtain ⟨a, ha⟩ := (hmem_mk y).mp hr
      refine ⟨Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) a, ?_⟩
      apply Subtype.ext
      dsimp only [φ]
      rw [QuotientAddGroup.eq]
      have hsub : Quotient.out (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) a) - a ∈
          Ideal.span {ϖ ^ d} :=
        Ideal.Quotient.eq.mp (Quotient.out_eq _)
      obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hsub
      refine ⟨-c, ?_⟩
      have hy : y = wF⁻¹ * algebraMap 𝒪 F a := by
        apply mul_left_cancel₀ hwF_ne
        rw [ha, ← mul_assoc, mul_inv_cancel₀ hwF_ne, one_mul]
      have hout : algebraMap 𝒪 F (Quotient.out (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) a)) =
          algebraMap 𝒪 F a + wF * algebraMap 𝒪 F c := by
        have hca : Quotient.out (Ideal.Quotient.mk (Ideal.span {ϖ ^ d}) a) = a + ϖ ^ d * c := by
          linear_combination hc
        rw [hca, map_add, map_mul, map_pow]
        simp [wF, val_uniformizerUnit]
      rw [hy, hout]
      field_simp [hwF_ne]
      simp [map_neg]
      ring
  rw [← Nat.card_congr (Equiv.ofBijective φ hbij), natCard_quotient_span_pow hϖ d]

/-- Subset of coset vectors `r ∈ (F ⧸ 𝒪)^m` sent into `𝒪^m` under left multiplication by `A`. -/
def integralCosetVecSet (𝒪 F : Type*) [CommRing 𝒪] [CommRing F] [Algebra 𝒪 F]
    {m : ℕ} (A : Matrix (Fin m) (Fin m) F) :
    Set (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) :=
  {r | ∀ i : Fin m,
    (∑ j : Fin m, A i j * Quotient.out (r j)) ∈ Set.range (algebraMap 𝒪 F)}

/-- Lattice coset index: for `A ∈ K_m ϖ^ν K_m` with `ν ≥ 0`, `integralCosetVecSet 𝒪 F A` has
exact cardinality `q ^ (∑ i, ν_i)`. -/
theorem natCard_integralCosetVecSet_of_mem_doubleCoset {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) {m : ℕ} {ν : Fin m → ℤ} (hν : ∀ i, 0 ≤ ν i)
    {A : GL (Fin m) F} (hA : A ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ ν)) :
    Nat.card (integralCosetVecSet 𝒪 F (A : Matrix (Fin m) (Fin m) F)) =
      residueCard 𝒪 ^ (∑ i : Fin m, (ν i).toNat) := by
  obtain ⟨k₁, ⟨L₁, rfl⟩, k₂, ⟨Q₁, rfl⟩, hA_eq⟩ := DoubleCoset.mem_doubleCoset.mp hA
  let Q_F : GL (Fin m) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) Q₁
  let L_F : GL (Fin m) F := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 F) L₁
  have hL_vec_iff : ∀ v : Fin m → F,
      (∀ i : Fin m, (∑ j : Fin m, (L_F : Matrix (Fin m) (Fin m) F) i j * v j) ∈
        Set.range (algebraMap 𝒪 F)) ↔
      (∀ i : Fin m, v i ∈ Set.range (algebraMap 𝒪 F)) := by
    intro v
    constructor
    · intro hLv i
      let w : Fin m → 𝒪 := fun a ↦ Classical.choose (hLv a)
      refine ⟨∑ a : Fin m, ((L₁⁻¹ : GL (Fin m) 𝒪) : Matrix (Fin m) (Fin m) 𝒪) i a * w a, ?_⟩
      have hLinv :
          ((L_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
            (L_F : Matrix (Fin m) (Fin m) F) = 1 :=
        Units.inv_mul L_F
      have hv_eq :
          v i = ∑ a : Fin m,
            ((L_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
              (∑ j : Fin m, (L_F : Matrix (Fin m) (Fin m) F) a j * v j) := by
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hsum_j : ∀ j : Fin m,
            (∑ a : Fin m,
              ((L_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
                (L_F : Matrix (Fin m) (Fin m) F) a j * v j) =
            (1 : Matrix (Fin m) (Fin m) F) i j * v j := by
          intro j
          rw [← Finset.sum_mul, ← Matrix.mul_apply, hLinv]
        simp_rw [hsum_j, Matrix.one_apply]
        simp
      rw [hv_eq, map_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, Classical.choose_spec (hLv a), ← map_inv]
      rfl
    · intro hv i
      refine ⟨∑ j : Fin m, (L₁ : Matrix (Fin m) (Fin m) 𝒪) i j * Classical.choose (hv j), ?_⟩
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [map_mul, Classical.choose_spec (hv j)]
      rfl
  let actQ : (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) → (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) :=
    fun r i ↦ QuotientAddGroup.mk (∑ j : Fin m, (Q_F : Matrix (Fin m) (Fin m) F) i j *
      Quotient.out (r j))
  let actQinv : (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) → (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) :=
    fun s i ↦ QuotientAddGroup.mk
      (∑ j : Fin m, ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i j * Quotient.out (s j))
  have hQ_left_inv : Function.LeftInverse actQinv actQ := by
    intro r
    funext i
    dsimp only [actQinv]
    let y : Fin m → F := fun a ↦ ∑ j : Fin m, (Q_F : Matrix (Fin m) (Fin m) F) a j *
      Quotient.out (r j)
    have hdiff : ∀ a : Fin m, ∃ c : 𝒪, Quotient.out (actQ r a) = y a + algebraMap 𝒪 F c := by
      intro a
      obtain ⟨c, hc⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq (actQ r a)).symm
      exact ⟨c, by linear_combination -hc⟩
    let c : Fin m → 𝒪 := fun a ↦ Classical.choose (hdiff a)
    rw [← Quotient.out_eq (r i), QuotientAddGroup.eq]
    have hQinvQ :
        ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
          (Q_F : Matrix (Fin m) (Fin m) F) = 1 :=
      Units.inv_mul Q_F
    have hterm : ∀ a : Fin m,
        ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * Quotient.out (actQ r a) =
          ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * y a +
            ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * algebraMap 𝒪 F (c a) := by
      intro a
      rw [Classical.choose_spec (hdiff a), mul_add]
    have hcalc :
        (∑ a : Fin m,
          ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * Quotient.out (actQ r a)) =
        Quotient.out (r i) +
          ∑ a : Fin m,
            ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * algebraMap 𝒪 F (c a) := by
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      simp_rw [y, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have hj : ∀ j : Fin m,
          (∑ a : Fin m,
            ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
              (Q_F : Matrix (Fin m) (Fin m) F) a j * Quotient.out (r j)) =
          (1 : Matrix (Fin m) (Fin m) F) i j * Quotient.out (r j) := by
        intro j
        rw [← Finset.sum_mul, ← Matrix.mul_apply, hQinvQ]
      simp_rw [hj, Matrix.one_apply]
      simp
    refine ⟨- ∑ a : Fin m, ((Q₁⁻¹ : GL (Fin m) 𝒪) : Matrix (Fin m) (Fin m) 𝒪) i a * c a, ?_⟩
    have hmap_sum :
        algebraMap 𝒪 F
          (- ∑ a : Fin m, ((Q₁⁻¹ : GL (Fin m) 𝒪) : Matrix (Fin m) (Fin m) 𝒪) i a * c a) =
        - ∑ a : Fin m,
            ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * algebraMap 𝒪 F (c a) := by
      rw [map_neg, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [map_mul, ← map_inv]
      rfl
    rw [hmap_sum, hcalc]
    ring
  have hmem_actQ : ∀ r : Fin m → (F ⧸ intAddSubgroup 𝒪 F),
      r ∈ integralCosetVecSet 𝒪 F (A : Matrix (Fin m) (Fin m) F) ↔
        ∀ i : Fin m, actQ r i ∈ scaledIntSet (𝒪 := 𝒪) (F := F) hϖ (ν i).toNat := by
    intro r
    let y : Fin m → F := fun j ↦ Quotient.out (r j)
    let z : Fin m → F := fun a ↦ ∑ j : Fin m, (Q_F : Matrix (Fin m) (Fin m) F) a j * y j
    have hAz : ∀ i : Fin m,
        (∑ j : Fin m, (A : Matrix (Fin m) (Fin m) F) i j * y j) =
          ∑ a : Fin m, (L_F : Matrix (Fin m) (Fin m) F) i a *
            ((uniformizerUnit F hϖ : F) ^ (ν a).toNat * z a) := by
      intro i
      have hmul_mat :
          (A : Matrix (Fin m) (Fin m) F) =
            (L_F : Matrix (Fin m) (Fin m) F) *
              Matrix.diagonal (fun a ↦ (uniformizerUnit F hϖ : F) ^ (ν a).toNat) *
              (Q_F : Matrix (Fin m) (Fin m) F) := by
        rw [hA_eq, Units.val_mul, Units.val_mul, uniformizerDiag_def, TauCeti.diagGL_coe]
        refine congrArg
          (fun D ↦ (L_F : Matrix (Fin m) (Fin m) F) * D * (Q_F : Matrix (Fin m) (Fin m) F)) ?_
        ext a b
        by_cases hab : a = b
        · subst hab
          have ha : ((ν a).toNat : ℤ) = ν a := Int.toNat_of_nonneg (hν a)
          simp only [Matrix.diagonal_apply_eq, Units.val_zpow_eq_zpow_val]
          rw [← zpow_natCast, ha]
        · simp [hab]
      rw [hmul_mat]
      simp_rw [z, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_mul]
      congr 1
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.mul_diagonal]
    have h1 :
        (∀ i : Fin m, (∑ j : Fin m, (A : Matrix (Fin m) (Fin m) F) i j * y j) ∈
          Set.range (algebraMap 𝒪 F)) ↔
        (∀ a : Fin m, (uniformizerUnit F hϖ : F) ^ (ν a).toNat * z a ∈
          Set.range (algebraMap 𝒪 F)) := by
      simp_rw [hAz]
      exact hL_vec_iff (fun a ↦ (uniformizerUnit F hϖ : F) ^ (ν a).toNat * z a)
    have h2 :
        (∀ a : Fin m, actQ r a ∈ scaledIntSet (𝒪 := 𝒪) (F := F) hϖ (ν a).toNat) ↔
        (∀ a : Fin m, (uniformizerUnit F hϖ : F) ^ (ν a).toNat * z a ∈
          Set.range (algebraMap 𝒪 F)) := by
      refine forall_congr' fun a ↦ ?_
      have hd_out : ∃ c : 𝒪, Quotient.out (actQ r a) = z a + algebraMap 𝒪 F c := by
        obtain ⟨c, hc⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq (actQ r a)).symm
        exact ⟨c, by linear_combination -hc⟩
      obtain ⟨c, hc⟩ := hd_out
      change (uniformizerUnit F hϖ : F) ^ (ν a).toNat * Quotient.out (actQ r a) ∈
          Set.range (algebraMap 𝒪 F) ↔
        (uniformizerUnit F hϖ : F) ^ (ν a).toNat * z a ∈ Set.range (algebraMap 𝒪 F)
      rw [hc, mul_add]
      constructor
      · rintro ⟨b, hb⟩
        refine ⟨b - ϖ ^ (ν a).toNat * c, ?_⟩
        rw [map_sub, hb, map_mul, map_pow, val_uniformizerUnit]
        ring
      · rintro ⟨b, hb⟩
        refine ⟨b + ϖ ^ (ν a).toNat * c, ?_⟩
        rw [map_add, hb, map_mul, map_pow, val_uniformizerUnit]
    exact h1.trans h2.symm
  let Φ : integralCosetVecSet 𝒪 F (A : Matrix (Fin m) (Fin m) F) →
      (∀ i : Fin m, scaledIntSet (𝒪 := 𝒪) (F := F) hϖ (ν i).toNat) :=
    fun r i ↦ ⟨actQ r.1 i, (hmem_actQ r.1).mp r.2 i⟩
  have hbij : Function.Bijective Φ := by
    constructor
    · intro r₁ r₂ h
      apply Subtype.ext
      have hact : actQ r₁.1 = actQ r₂.1 := funext fun i ↦ congrArg Subtype.val (congrFun h i)
      exact hQ_left_inv.injective hact
    · intro t
      let s : Fin m → (F ⧸ intAddSubgroup 𝒪 F) := fun i ↦ (t i).1
      let r₀ : Fin m → (F ⧸ intAddSubgroup 𝒪 F) := actQinv s
      have hact_r₀ : actQ r₀ = s := by
        funext i
        dsimp only [actQ, r₀]
        let y : Fin m → F := fun a ↦
          ∑ j : Fin m, ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a j *
            Quotient.out (s j)
        have hdiff : ∀ a : Fin m, ∃ c : 𝒪, Quotient.out (actQinv s a) = y a + algebraMap 𝒪 F c := by
          intro a
          obtain ⟨c, hc⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq (actQinv s a)).symm
          exact ⟨c, by linear_combination -hc⟩
        let c : Fin m → 𝒪 := fun a ↦ Classical.choose (hdiff a)
        have hs_eq : s i = QuotientAddGroup.mk (Quotient.out (s i)) := (Quotient.out_eq (s i)).symm
        rw [hs_eq, QuotientAddGroup.eq]
        have hQQinv :
            (Q_F : Matrix (Fin m) (Fin m) F) *
              ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) = 1 :=
          Units.mul_inv Q_F
        have hterm : ∀ a : Fin m,
            (Q_F : Matrix (Fin m) (Fin m) F) i a * Quotient.out (actQinv s a) =
              (Q_F : Matrix (Fin m) (Fin m) F) i a * y a +
                (Q_F : Matrix (Fin m) (Fin m) F) i a * algebraMap 𝒪 F (c a) := by
          intro a
          rw [Classical.choose_spec (hdiff a), mul_add]
        have hcalc :
            (∑ a : Fin m, (Q_F : Matrix (Fin m) (Fin m) F) i a * Quotient.out (actQinv s a)) =
            Quotient.out (s i) +
              ∑ a : Fin m, (Q_F : Matrix (Fin m) (Fin m) F) i a * algebraMap 𝒪 F (c a) := by
          simp_rw [hterm, Finset.sum_add_distrib]
          congr 1
          simp_rw [y, Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          have hj : ∀ j : Fin m,
              (∑ a : Fin m,
                (Q_F : Matrix (Fin m) (Fin m) F) i a *
                  ((Q_F⁻¹ : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a j *
                  Quotient.out (s j)) =
              (1 : Matrix (Fin m) (Fin m) F) i j * Quotient.out (s j) := by
            intro j
            rw [← Finset.sum_mul, ← Matrix.mul_apply, hQQinv]
          simp_rw [hj, Matrix.one_apply]
          simp
        refine ⟨- ∑ a : Fin m, (Q₁ : Matrix (Fin m) (Fin m) 𝒪) i a * c a, ?_⟩
        rw [hcalc, map_neg, map_sum]
        have hsum_c :
            (∑ a : Fin m, algebraMap 𝒪 F ((Q₁ : Matrix (Fin m) (Fin m) 𝒪) i a * c a)) =
              ∑ a : Fin m, (Q_F : Matrix (Fin m) (Fin m) F) i a * algebraMap 𝒪 F (c a) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [map_mul]
          rfl
        rw [hsum_c]
        ring
      have hr₀_mem : r₀ ∈ integralCosetVecSet 𝒪 F (A : Matrix (Fin m) (Fin m) F) := by
        rw [hmem_actQ, hact_r₀]
        exact fun i ↦ (t i).2
      refine ⟨⟨r₀, hr₀_mem⟩, funext fun i ↦ Subtype.ext ?_⟩
      exact congrFun hact_r₀ i
  rw [Nat.card_congr (Equiv.ofBijective Φ hbij), Nat.card_pi]
  simp_rw [natCard_scaledIntSet hϖ, Finset.prod_pow_eq_pow_sum]

/-- Block `(m + 1) × (m + 1)` matrix with top-left `m × m` block `U`, last column `z`, and bottom
row `(0, ..., 0, 1)`. -/
def blockUnipMat {R : Type*} [CommRing R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (z : Fin m → R) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of (Fin.lastCases (Pi.single (Fin.last m) 1)
    fun i ↦ Fin.lastCases (z i) (fun j ↦ U i j))

/-- Definitional formula for `blockUnipMat`. -/
theorem blockUnipMat_def {R : Type*} [CommRing R] {m : ℕ}
    (U : Matrix (Fin m) (Fin m) R) (z : Fin m → R) :
    blockUnipMat U z =
      Matrix.of (Fin.lastCases (Pi.single (Fin.last m) 1)
        fun i ↦ Fin.lastCases (z i) (fun j ↦ U i j)) :=
  rfl

/-- Semidirect multiplication law for `blockUnipMat`. -/
theorem blockUnipMat_mul {R : Type*} [CommRing R] {m : ℕ}
    (U₁ U₂ : Matrix (Fin m) (Fin m) R) (z₁ z₂ : Fin m → R) :
    blockUnipMat U₁ z₁ * blockUnipMat U₂ z₂ =
      blockUnipMat (U₁ * U₂) (fun i ↦ (∑ a : Fin m, U₁ i a * z₂ a) + z₁ i) := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [blockUnipMat]
    · simp [blockUnipMat]
  · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [blockUnipMat]
    · simp [blockUnipMat, Matrix.mul_apply]

/-- `blockUnipMat U z` is upper-unitriangular whenever `U` is upper-unitriangular. -/
theorem isUpperUnitriangular_blockUnipMat {R : Type*} [CommRing R] {m : ℕ}
    {U : Matrix (Fin m) (Fin m) R} (hU : U.IsUpperUnitriangular) (z : Fin m → R) :
    (blockUnipMat U z).IsUpperUnitriangular := by
  rw [Matrix.isUpperUnitriangular_def]
  refine ⟨?_, fun i ↦ ?_⟩
  · intro i j hij
    change j < i at hij
    revert hij
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij
        exact False.elim (lt_irrefl _ hij)
      · intro _
        simp [blockUnipMat]
    · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · intro hij
        exact False.elim ((Fin.castSucc_lt_last i').not_gt hij)
      · intro hij
        have hij' : j' < i' := Fin.castSucc_lt_castSucc_iff.mp hij
        simpa [blockUnipMat] using hU.isUpperTriangular hij'
  · refine Fin.lastCases ?_ (fun i' ↦ ?_) i
    · simp [blockUnipMat]
    · simpa [blockUnipMat] using hU.apply_diag i'

/-- Block upper-unitriangular group element in `unipotentGL R (m + 1)` built from `u` and `z`. -/
def blockUnipElem {R : Type*} [CommRing R] {m : ℕ}
    (u : unipotentGL R m) (z : Fin m → R) : unipotentGL R (m + 1) :=
  let hU := mem_unipotentGL_iff.mp u.2
  let hB := isUpperUnitriangular_blockUnipMat hU z
  ⟨hB.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hB⟩

/-- Underlying matrix of `blockUnipElem u z` equals `blockUnipMat u z`. -/
@[scoped simp]
theorem coe_blockUnipElem {R : Type*} [CommRing R] {m : ℕ}
    (u : unipotentGL R m) (z : Fin m → R) :
    ((blockUnipElem u z).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) =
      blockUnipMat (u.1 : Matrix (Fin m) (Fin m) R) z := by
  dsimp only [blockUnipElem]
  exact Matrix.IsUpperUnitriangular.coe_toGL _

/-- Semidirect unipotent coset equivalence
`(N_m(F) ⧸ N_m(𝒪)) × (F ⧸ 𝒪)^m ≃ N_{m+1}(F) ⧸ N_{m+1}(𝒪)`. -/
def unipStepEquiv (𝒪 F : Type*) [CommRing 𝒪]
    [Field F] [Algebra 𝒪 F] (m : ℕ) :
    (unipotentGL F m ⧸ integralUnipotentGL 𝒪 F m) ×
        (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) ≃
      (unipotentGL F (m + 1) ⧸ integralUnipotentGL 𝒪 F (m + 1)) := by
  let fwd :
      (unipotentGL F m ⧸ integralUnipotentGL 𝒪 F m) ×
          (Fin m → (F ⧸ intAddSubgroup 𝒪 F)) →
        (unipotentGL F (m + 1) ⧸ integralUnipotentGL 𝒪 F (m + 1)) :=
    fun p ↦
      let u₀ := Quotient.out p.1
      QuotientGroup.mk
        (blockUnipElem u₀
          (fun i ↦ ∑ a : Fin m, (u₀.1 : Matrix (Fin m) (Fin m) F) i a * Quotient.out (p.2 a)))
  refine Equiv.ofBijective fwd ⟨?_, ?_⟩
  · rintro ⟨q₁, r₁⟩ ⟨q₂, r₂⟩ h
    have hrel_sub :
        (blockUnipElem (Quotient.out q₁)
          (fun i ↦ ∑ a : Fin m,
            ((Quotient.out q₁).1 : Matrix (Fin m) (Fin m) F) i a * Quotient.out (r₁ a)))⁻¹ *
        (blockUnipElem (Quotient.out q₂)
          (fun i ↦ ∑ a : Fin m,
            ((Quotient.out q₂).1 : Matrix (Fin m) (Fin m) F) i a * Quotient.out (r₂ a))) ∈
        integralUnipotentGL 𝒪 F (m + 1) :=
      QuotientGroup.eq.mp h
    let u₁ := Quotient.out q₁
    let u₂ := Quotient.out q₂
    let z₁ : Fin m → F := fun i ↦ ∑ a : Fin m, (u₁.1 : Matrix (Fin m) (Fin m) F) i a *
      Quotient.out (r₁ a)
    let z₂ : Fin m → F := fun i ↦ ∑ a : Fin m, (u₂.1 : Matrix (Fin m) (Fin m) F) i a *
      Quotient.out (r₂ a)
    have hinv_b₁ :
        (blockUnipElem u₁ z₁)⁻¹ =
          blockUnipElem u₁⁻¹ (fun i ↦ - Quotient.out (r₁ i)) := by
      apply mul_right_cancel (b := blockUnipElem u₁ z₁)
      rw [inv_mul_cancel]
      symm
      apply Subtype.ext
      apply Units.ext
      change ((blockUnipElem u₁⁻¹ (fun i ↦ - Quotient.out (r₁ i))).1 :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        ((blockUnipElem u₁ z₁).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1
      rw [coe_blockUnipElem, coe_blockUnipElem, blockUnipMat_mul]
      have hu_inv :
          (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
            (u₁.1 : Matrix (Fin m) (Fin m) F) = 1 :=
        Units.inv_mul u₁.1
      have hz_cancel :
          (fun i ↦
            (∑ a : Fin m,
              (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * z₁ a) +
              (- Quotient.out (r₁ i))) = 0 := by
        funext i
        simp_rw [z₁, Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hj : ∀ b : Fin m,
            (∑ a : Fin m,
              (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
                (u₁.1 : Matrix (Fin m) (Fin m) F) a b * Quotient.out (r₁ b)) =
            (1 : Matrix (Fin m) (Fin m) F) i b * Quotient.out (r₁ b) := by
          intro b
          rw [← Finset.sum_mul, ← Matrix.mul_apply, hu_inv]
        simp_rw [hj, Matrix.one_apply]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          add_neg_cancel, Pi.zero_apply]
      rw [hu_inv, hz_cancel]
      ext a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [blockUnipMat]
        · simp [blockUnipMat, Matrix.one_apply, (Fin.castSucc_lt_last b').ne']
      · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [blockUnipMat, (Fin.castSucc_lt_last _).ne]
        · simp [blockUnipMat, Matrix.one_apply]
    have hprod_mat :
        ((((blockUnipElem u₁ z₁)⁻¹ * blockUnipElem u₂ z₂ : unipotentGL F (m + 1)).1 :
          GL (Fin (m + 1)) F) : Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
        blockUnipMat
          ((((u₁⁻¹ * u₂ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F))
          (fun i ↦
            (∑ a : Fin m,
              (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * z₂ a) -
              Quotient.out (r₁ i)) := by
      rw [hinv_b₁]
      change ((blockUnipElem u₁⁻¹ (fun i ↦ - Quotient.out (r₁ i))).1 :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        ((blockUnipElem u₂ z₂).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = _
      rw [coe_blockUnipElem, coe_blockUnipElem, blockUnipMat_mul]
      simp only [sub_eq_add_neg]
      rfl
    have hint_entries :=
      (mem_integralGL_of_mem_unipotentGL_iff ((blockUnipElem u₁ z₁)⁻¹ * blockUnipElem u₂ z₂).2).mp
        hrel_sub
    have hq_rel : u₁⁻¹ * u₂ ∈ integralUnipotentGL 𝒪 F m := by
      change (u₁⁻¹ * u₂).1 ∈ integralGL 𝒪 F m
      rw [mem_integralGL_of_mem_unipotentGL_iff (u₁⁻¹ * u₂).2]
      intro i j hij
      have hij_succ : i.castSucc < j.castSucc := Fin.castSucc_lt_castSucc_iff.mpr hij
      have h1 := hint_entries i.castSucc j.castSucc hij_succ
      rw [hprod_mat] at h1
      simpa [blockUnipMat] using h1
    have hq_eq : q₁ = q₂ := by
      rw [← Quotient.out_eq q₁, ← Quotient.out_eq q₂]
      exact QuotientGroup.eq.mpr hq_rel
    subst hq_eq
    refine Prod.ext rfl (funext fun i ↦ ?_)
    dsimp only
    have hcol := hint_entries i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
    rw [hprod_mat] at hcol
    have hz₂_cancel :
        (∑ a : Fin m,
          (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a * z₂ a) =
        Quotient.out (r₂ i) := by
      have hu_inv :
          (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
            (u₁.1 : Matrix (Fin m) (Fin m) F) = 1 :=
        Units.inv_mul u₁.1
      simp_rw [z₂, u₂, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      have hj : ∀ b : Fin m,
          (∑ a : Fin m,
            (((u₁⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
              (u₁.1 : Matrix (Fin m) (Fin m) F) a b * Quotient.out (r₂ b)) =
          (1 : Matrix (Fin m) (Fin m) F) i b * Quotient.out (r₂ b) := by
        intro b
        rw [← Finset.sum_mul, ← Matrix.mul_apply, hu_inv]
      have hsum_ite :
          ∑ b : Fin m, (1 : Matrix (Fin m) (Fin m) F) i b * Quotient.out (r₂ b) =
            Quotient.out (r₂ i) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro hi
          exact False.elim (hi (Finset.mem_univ i))
      exact (Finset.sum_congr rfl fun b _ ↦ hj b).trans hsum_ite
    simp only [blockUnipMat, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last,
      hz₂_cancel] at hcol
    obtain ⟨c, hc⟩ := hcol
    rw [← Quotient.out_eq (r₁ i), ← Quotient.out_eq (r₂ i), QuotientAddGroup.eq]
    exact ⟨c, by linear_combination hc⟩
  · intro q_big
    obtain ⟨u_big, rfl⟩ := QuotientGroup.mk_surjective q_big
    let U_tl : Matrix (Fin m) (Fin m) F :=
      (u_big.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F).submatrix Fin.castSucc Fin.castSucc
    have hU_tl : U_tl.IsUpperUnitriangular := by
      rw [Matrix.isUpperUnitriangular_def]
      refine ⟨?_, fun i ↦ ?_⟩
      · intro i j hij
        change j < i at hij
        exact (mem_unipotentGL_iff.mp u_big.2).isUpperTriangular
          (Fin.castSucc_lt_castSucc_iff.mpr hij)
      · exact (mem_unipotentGL_iff.mp u_big.2).apply_diag i.castSucc
    let u_tl : unipotentGL F m :=
      ⟨hU_tl.toGL, TauCeti.UpperUnitriangularGroup.toGL_mem_upperUnitriangularGroup hU_tl⟩
    let q' : unipotentGL F m ⧸ integralUnipotentGL 𝒪 F m := QuotientGroup.mk u_tl
    let u₀ : unipotentGL F m := Quotient.out q'
    let z_big : Fin m → F := fun i ↦
      (u_big.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc (Fin.last m)
    let y : Fin m → F := fun a ↦
      ∑ b : Fin m,
        (((u₀⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) a b * z_big b
    let r : Fin m → (F ⧸ intAddSubgroup 𝒪 F) := fun a ↦ QuotientAddGroup.mk (y a)
    refine ⟨(q', r), ?_⟩
    dsimp only [fwd]
    rw [QuotientGroup.eq]
    let w_lhs :=
      blockUnipElem u₀
        (fun i ↦ ∑ a : Fin m, (u₀.1 : Matrix (Fin m) (Fin m) F) i a * Quotient.out (r a))
    have hinv_lhs :
        w_lhs⁻¹ = blockUnipElem u₀⁻¹ (fun i ↦ - Quotient.out (r i)) := by
      apply mul_right_cancel (b := w_lhs)
      rw [inv_mul_cancel]
      symm
      apply Subtype.ext
      apply Units.ext
      change ((blockUnipElem u₀⁻¹ (fun i ↦ - Quotient.out (r i))).1 :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        (w_lhs.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = 1
      rw [coe_blockUnipElem, coe_blockUnipElem, blockUnipMat_mul]
      have hu_inv :
          (((u₀⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) *
            (u₀.1 : Matrix (Fin m) (Fin m) F) = 1 :=
        Units.inv_mul u₀.1
      have hz_c :
          (fun i ↦
            (∑ a : Fin m,
              (((u₀⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
                (∑ c : Fin m, (u₀.1 : Matrix (Fin m) (Fin m) F) a c * Quotient.out (r c))) +
              (- Quotient.out (r i))) = 0 := by
        funext i
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        have hj : ∀ c : Fin m,
            (∑ a : Fin m,
              (((u₀⁻¹ : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
                (u₀.1 : Matrix (Fin m) (Fin m) F) a c * Quotient.out (r c)) =
            (1 : Matrix (Fin m) (Fin m) F) i c * Quotient.out (r c) := by
          intro c
          rw [← Finset.sum_mul, ← Matrix.mul_apply, hu_inv]
        simp_rw [hj, Matrix.one_apply]
        simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
          add_neg_cancel, Pi.zero_apply]
      rw [hu_inv, hz_c]
      ext a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [blockUnipMat]
        · simp [blockUnipMat, Matrix.one_apply, (Fin.castSucc_lt_last b').ne']
      · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [blockUnipMat, (Fin.castSucc_lt_last _).ne]
        · simp [blockUnipMat, Matrix.one_apply]
    have hu_big_eq : u_big = blockUnipElem u_tl z_big := by
      apply Subtype.ext
      apply Units.ext
      rw [coe_blockUnipElem]
      ext a b
      refine Fin.lastCases ?_ (fun a' ↦ ?_) a
      · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [blockUnipMat, (mem_unipotentGL_iff.mp u_big.2).apply_diag (Fin.last m)]
        · have hgt : b'.castSucc < Fin.last m := Fin.castSucc_lt_last b'
          have hu0 :
              (u_big.1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) (Fin.last m) b'.castSucc = 0 :=
            (mem_unipotentGL_iff.mp u_big.2).isUpperTriangular hgt
          rw [hu0]
          simp [blockUnipMat]
      · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
        · simp [blockUnipMat, z_big]
        · have hcoe_tl : (u_tl.1 : Matrix (Fin m) (Fin m) F) = U_tl :=
            Matrix.IsUpperUnitriangular.coe_toGL hU_tl
          simp [blockUnipMat, hcoe_tl, U_tl]
    change (w_lhs⁻¹ * u_big).1 ∈ integralGL 𝒪 F (m + 1)
    rw [mem_integralGL_of_mem_unipotentGL_iff (w_lhs⁻¹ * u_big).2]
    have hprod_eq :
        (((w_lhs⁻¹ * u_big : unipotentGL F (m + 1)).1 : GL (Fin (m + 1)) F) :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) =
        blockUnipMat
          ((((u₀⁻¹ * u_tl : unipotentGL F m).1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F))
          (fun i ↦ y i - Quotient.out (r i)) := by
      rw [hinv_lhs, hu_big_eq]
      change ((blockUnipElem u₀⁻¹ (fun i ↦ - Quotient.out (r i))).1 :
          Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
        ((blockUnipElem u_tl z_big).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) = _
      rw [coe_blockUnipElem, coe_blockUnipElem, blockUnipMat_mul]
      simp only [sub_eq_add_neg]
      rfl
    have hk_tl_sub : u₀⁻¹ * u_tl ∈ integralUnipotentGL 𝒪 F m :=
      QuotientGroup.eq.mp (Quotient.out_eq q')
    have hk_tl : (u₀⁻¹ * u_tl).1 ∈ integralGL 𝒪 F m := hk_tl_sub
    have hk_tl_entries := (mem_integralGL_of_mem_unipotentGL_iff (u₀⁻¹ * u_tl).2).mp hk_tl
    intro a b hab
    rw [hprod_eq]
    revert hab
    refine Fin.lastCases ?_ (fun a' ↦ ?_) a
    · intro hab
      exact False.elim ((Fin.le_last b).not_gt hab)
    · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
      · intro _
        simp only [blockUnipMat, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        obtain ⟨c, hc⟩ := QuotientAddGroup.eq.mp (Quotient.out_eq (r a'))
        exact ⟨c, by linear_combination hc⟩
      · intro hab
        simpa [blockUnipMat] using hk_tl_entries a' b' (Fin.castSucc_lt_castSucc_iff.mp hab)

/-- Exact diagonal Cartan orbital cardinality: for any antitone `λ : Fin n → ℤ`, the unipotent
orbital fiber `𝒪_λ(ϖ^λ)` has cardinality `q ^ τ(λ)`. -/
theorem natCard_unipotentOrbitalSet_cartan {𝒪 F : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    [Finite (𝒪 ⧸ IsLocalRing.maximalIdeal 𝒪)]
    [Field F] [Algebra 𝒪 F] [IsFractionRing 𝒪 F]
    {ϖ : 𝒪} (hϖ : Irreducible ϖ) :
    ∀ {n : ℕ} {lam : Fin n → ℤ}, Antitone lam →
      Nat.card (unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) lam) =
        residueCard 𝒪 ^ (weylDoubleSum lam).toNat
  | 0, lam, _ => by
    have h0 : weylDoubleSum lam = 0 := by simp [weylDoubleSum_def]
    rw [h0, Int.toNat_zero, pow_zero]
    let q₀ : unipotentGL F 0 ⧸ integralUnipotentGL 𝒪 F 0 := QuotientGroup.mk 1
    have hq₀ : q₀ ∈ unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) lam := by
      rw [mem_unipotentOrbitalSet_mk]
      have heq1 : uniformizerDiag F hϖ lam * (1 : unipotentGL F 0).1 = uniformizerDiag F hϖ lam :=
        mul_one _
      rw [heq1]
      exact DoubleCoset.mem_doubleCoset_self _ _ _
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨q₀, hq₀⟩, fun x ↦ Subtype.ext ?_⟩
    obtain ⟨u, hu⟩ := QuotientGroup.mk_surjective x.1
    rw [← hu]
    have hu1 : u = 1 := Subsingleton.elim u 1
    rw [hu1]
  | m + 1, lam, hlam => by
    let lam' : Fin m → ℤ := lam ∘ Fin.castSucc
    have hlam' : Antitone lam' := fun i j hij ↦ hlam (Fin.castSucc_le_castSucc_iff.mpr hij)
    let ν : Fin m → ℤ := fun i ↦ lam i.castSucc - lam (Fin.last m)
    have hν : ∀ i : Fin m, 0 ≤ ν i := by
      intro i
      have hle : lam (Fin.last m) ≤ lam i.castSucc := hlam (Fin.le_last i.castSucc)
      dsimp only [ν]
      omega
    let S_base := unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam') lam'
    let Fiber : S_base → Type _ := fun q' ↦
      integralCosetVecSet 𝒪 F
        ((uniformizerDiag F hϖ ν * (Quotient.out q'.1).1 : GL (Fin m) F) :
          Matrix (Fin m) (Fin m) F)
    have hmem_step :
        ∀ (q' : unipotentGL F m ⧸ integralUnipotentGL 𝒪 F m)
          (r : Fin m → (F ⧸ intAddSubgroup 𝒪 F)),
          unipStepEquiv 𝒪 F m (q', r) ∈
              unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) lam ↔
            q' ∈ S_base ∧
              r ∈ integralCosetVecSet 𝒪 F
                ((uniformizerDiag F hϖ ν * (Quotient.out q').1 : GL (Fin m) F) :
                  Matrix (Fin m) (Fin m) F) := by
      intro q' r
      let u₀ := Quotient.out q'
      let z : Fin m → F := fun i ↦ ∑ a : Fin m, (u₀.1 : Matrix (Fin m) (Fin m) F) i a *
        Quotient.out (r a)
      change QuotientGroup.mk (blockUnipElem u₀ z) ∈
          unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) lam ↔ _
      rw [mem_unipotentOrbitalSet_mk, uniformizerDiag_mul_unipotent_mem_cartan_iff hϖ hlam
        (blockUnipElem u₀ z).2]
      let v_big : GL (Fin (m + 1)) F :=
        uniformizerDiag F hϖ lam * (blockUnipElem u₀ z).1 * (uniformizerDiag F hϖ lam)⁻¹
      have hv_big_mat : ∀ a b : Fin (m + 1),
          (v_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b =
            (uniformizerUnit F hϖ : F) ^ lam a *
              ((blockUnipElem u₀ z).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) a b *
              (uniformizerUnit F hϖ : F) ^ (-lam b) := by
        intro a b
        change ((uniformizerDiag F hϖ lam).val *
          ((blockUnipElem u₀ z).1 : Matrix (Fin (m + 1)) (Fin (m + 1)) F) *
          (uniformizerDiag F hϖ lam)⁻¹.val) a b = _
        rw [uniformizerDiag_neg, uniformizerDiag_def, uniformizerDiag_def, TauCeti.diagGL_coe,
          TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp [Units.val_zpow_eq_zpow_val]
      have hv_big_unip : v_big ∈ unipotentGL F (m + 1) := by
        rw [mem_unipotentGL_iff, Matrix.isUpperUnitriangular_def]
        refine ⟨mem_borelGL_iff.mp ((borelGL F (m + 1)).mul_mem
          ((borelGL F (m + 1)).mul_mem (uniformizerDiag_mem_borelGL F hϖ lam)
            (unipotentGL_le_borelGL F (m + 1) (blockUnipElem u₀ z).2))
          ((borelGL F (m + 1)).inv_mem (uniformizerDiag_mem_borelGL F hϖ lam))), fun i ↦ ?_⟩
        rw [hv_big_mat i i, (mem_unipotentGL_iff.mp (blockUnipElem u₀ z).2).apply_diag i,
          mul_one, zpow_neg,
          mul_inv_cancel₀ (zpow_ne_zero (lam i) (Units.ne_zero (uniformizerUnit F hϖ)))]
      let v_tl : GL (Fin m) F :=
        uniformizerDiag F hϖ lam' * u₀.1 * (uniformizerDiag F hϖ lam')⁻¹
      have hv_tl_mat : ∀ a b : Fin m,
          (v_tl : Matrix (Fin m) (Fin m) F) a b =
            (uniformizerUnit F hϖ : F) ^ lam' a * (u₀.1 : Matrix (Fin m) (Fin m) F) a b *
              (uniformizerUnit F hϖ : F) ^ (-lam' b) := by
        intro a b
        change ((uniformizerDiag F hϖ lam').val * (u₀.1 : Matrix (Fin m) (Fin m) F) *
          (uniformizerDiag F hϖ lam')⁻¹.val) a b = _
        rw [uniformizerDiag_neg, uniformizerDiag_def, uniformizerDiag_def, TauCeti.diagGL_coe,
          TauCeti.diagGL_coe, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp [Units.val_zpow_eq_zpow_val]
      have hv_tl_unip : v_tl ∈ unipotentGL F m := by
        rw [mem_unipotentGL_iff, Matrix.isUpperUnitriangular_def]
        refine ⟨mem_borelGL_iff.mp ((borelGL F m).mul_mem
          ((borelGL F m).mul_mem (uniformizerDiag_mem_borelGL F hϖ lam')
            (unipotentGL_le_borelGL F m u₀.2))
          ((borelGL F m).inv_mem (uniformizerDiag_mem_borelGL F hϖ lam'))), fun i ↦ ?_⟩
        rw [hv_tl_mat i i, (mem_unipotentGL_iff.mp u₀.2).apply_diag i, mul_one, zpow_neg,
          mul_inv_cancel₀ (zpow_ne_zero (lam' i) (Units.ne_zero (uniformizerUnit F hϖ)))]
      have hq'_iff : q' ∈ S_base ↔ v_tl ∈ integralGL 𝒪 F m := by
        change uniformizerDiag F hϖ lam' * u₀.1 ∈ glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam') ↔ _
        exact uniformizerDiag_mul_unipotent_mem_cartan_iff hϖ hlam' u₀.2
      rw [mem_integralGL_of_mem_unipotentGL_iff hv_big_unip, hq'_iff,
        mem_integralGL_of_mem_unipotentGL_iff hv_tl_unip]
      have hv_tl_entry : ∀ i j : Fin m,
          (v_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc j.castSucc =
            (v_tl : Matrix (Fin m) (Fin m) F) i j := by
        intro i j
        rw [hv_big_mat, hv_tl_mat, coe_blockUnipElem]
        simp [blockUnipMat, lam']
      have hv_col_entry : ∀ i : Fin m,
          (v_big : Matrix (Fin (m + 1)) (Fin (m + 1)) F) i.castSucc (Fin.last m) =
            ∑ a : Fin m,
              ((uniformizerDiag F hϖ ν * u₀.1 : GL (Fin m) F) : Matrix (Fin m) (Fin m) F) i a *
                Quotient.out (r a) := by
        intro i
        have hexp :
            (uniformizerUnit F hϖ : F) ^ lam i.castSucc * z i *
              (uniformizerUnit F hϖ : F) ^ (-lam (Fin.last m)) =
            (uniformizerUnit F hϖ : F) ^ ν i * z i := by
          rw [mul_right_comm, ← zpow_add₀ (Units.ne_zero (uniformizerUnit F hϖ))]
          rfl
        rw [hv_big_mat, coe_blockUnipElem]
        simp only [blockUnipMat, Matrix.of_apply, Fin.lastCases_castSucc, Fin.lastCases_last]
        rw [hexp]
        simp_rw [z, Finset.mul_sum, ← mul_assoc]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Units.val_mul, uniformizerDiag_def, TauCeti.diagGL_coe, Matrix.diagonal_mul,
          Units.val_zpow_eq_zpow_val]
      constructor
      · intro hbig
        refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
        · rw [← hv_tl_entry]
          exact hbig i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
        · rw [← hv_col_entry]
          exact hbig i.castSucc (Fin.last m) (Fin.castSucc_lt_last i)
      · rintro ⟨htl, hcol⟩ a b hab
        revert hab
        refine Fin.lastCases ?_ (fun a' ↦ ?_) a
        · intro hab
          exact False.elim ((Fin.le_last b).not_gt hab)
        · refine Fin.lastCases ?_ (fun b' ↦ ?_) b
          · intro _
            rw [hv_col_entry]
            exact hcol a'
          · intro hab
            rw [hv_tl_entry]
            exact htl a' b' (Fin.castSucc_lt_castSucc_iff.mp hab)
    let e_sigma :
        (Σ q' : S_base, Fiber q') ≃
          unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) lam :=
      Equiv.ofBijective
        (fun s ↦ ⟨unipStepEquiv 𝒪 F m (s.1.1, s.2.1), (hmem_step s.1.1 s.2.1).mpr ⟨s.1.2, s.2.2⟩⟩)
        ⟨fun s₁ s₂ h ↦ by
          rcases s₁ with ⟨q₁, r₁⟩
          rcases s₂ with ⟨q₂, r₂⟩
          have hp := (unipStepEquiv 𝒪 F m).injective (congrArg Subtype.val h)
          have hq : q₁ = q₂ := Subtype.ext (congrArg Prod.fst hp)
          subst hq
          exact Sigma.ext rfl (heq_of_eq (Subtype.ext (congrArg Prod.snd hp))),
        fun y ↦ by
          obtain ⟨⟨q', r⟩, hqr⟩ := (unipStepEquiv 𝒪 F m).surjective y.1
          have hy_mem : unipStepEquiv 𝒪 F m (q', r) ∈
              unipotentOrbitalSet 𝒪 F hϖ (uniformizerDiag F hϖ lam) lam := hqr ▸ y.2
          obtain ⟨hq', hr⟩ := (hmem_step q' r).mp hy_mem
          exact ⟨⟨⟨q', hq'⟩, ⟨r, hr⟩⟩, Subtype.ext hqr⟩⟩
    have hcard_fiber : ∀ q' : S_base,
        Nat.card (Fiber q') = residueCard 𝒪 ^ (∑ i : Fin m, (ν i).toNat) := by
      intro q'
      apply natCard_integralCosetVecSet_of_mem_doubleCoset hϖ hν
      have hq'_dc : uniformizerDiag F hϖ lam' * (Quotient.out q'.1).1 ∈
          glDoubleCoset 𝒪 F (uniformizerDiag F hϖ lam') := q'.2
      obtain ⟨k₁, hk₁, k₂, hk₂, hkq⟩ := DoubleCoset.mem_doubleCoset.mp hq'_dc
      refine DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hk₁, k₂, hk₂, ?_⟩
      have hν_eq : ν = (fun _ ↦ -lam (Fin.last m)) + lam' := by
        funext i
        dsimp only [ν, lam', Pi.add_apply, Function.comp_apply]
        ring
      have hcomm := uniformizerDiag_const_mul_comm F hϖ (-lam (Fin.last m)) k₁
      calc
        uniformizerDiag F hϖ ν * (Quotient.out q'.1).1
          = uniformizerDiag F hϖ (fun _ ↦ -lam (Fin.last m)) *
              (uniformizerDiag F hϖ lam' * (Quotient.out q'.1).1) := by
              rw [hν_eq, uniformizerDiag_add, mul_assoc]
        _ = uniformizerDiag F hϖ (fun _ ↦ -lam (Fin.last m)) *
              (k₁ * uniformizerDiag F hϖ lam' * k₂) := by rw [hkq]
        _ = k₁ * (uniformizerDiag F hϖ (fun _ ↦ -lam (Fin.last m)) *
              uniformizerDiag F hϖ lam') * k₂ := by
              simp only [mul_assoc]
              rw [← mul_assoc _ k₁, hcomm]
              simp [mul_assoc]
        _ = k₁ * uniformizerDiag F hϖ ν * k₂ := by
              rw [← uniformizerDiag_add, ← hν_eq]
    have hfin_base : Finite S_base := finite_unipotentOrbitalSet hϖ _ lam'
    have hfin_fib : ∀ q' : S_base, Finite (Fiber q') := by
      intro q'
      apply Nat.finite_of_card_ne_zero
      rw [hcard_fiber q']
      exact pow_ne_zero _ (Nat.ne_zero_of_lt (two_le_residueCard 𝒪))
    let ftB : Fintype S_base := @Fintype.ofFinite S_base hfin_base
    have hsigma : Nat.card (Σ q' : S_base, Fiber q') =
        ∑ q' ∈ @Finset.univ S_base ftB, Nat.card (Fiber q') :=
      @Nat.card_sigma S_base Fiber ftB hfin_fib
    have hcard_univ : (@Finset.univ S_base ftB).card = Nat.card S_base :=
      (@Nat.card_eq_fintype_card S_base ftB).symm
    have hcard_base : Nat.card S_base = residueCard 𝒪 ^ (weylDoubleSum lam').toNat :=
      natCard_unipotentOrbitalSet_cartan hϖ hlam'
    rw [← Nat.card_congr e_sigma, hsigma]
    simp_rw [hcard_fiber]
    rw [Finset.sum_const, hcard_univ, hcard_base, smul_eq_mul, ← pow_add]
    congr 1
    have hw_succ := weylDoubleSum_succ lam
    have hw_nonneg' := weylDoubleSum_nonneg_of_antitone hlam'
    have hν_sum :
        ((∑ i : Fin m, (ν i).toNat : ℕ) : ℤ) =
          ∑ i : Fin m, (lam i.castSucc - lam (Fin.last m)) := by
      push_cast
      refine Finset.sum_congr rfl fun i _ ↦ Int.toNat_of_nonneg (hν i)
    have hw_nonneg := weylDoubleSum_nonneg_of_antitone hlam
    have hz_eq :
        (weylDoubleSum lam : ℤ) =
          (((weylDoubleSum lam').toNat + ∑ i : Fin m, (ν i).toNat : ℕ) : ℤ) := by
      rw [Nat.cast_add, Int.toNat_of_nonneg hw_nonneg', hν_sum, ← hw_succ]
    omega

/-- Concrete `2`-adic rank-`2` Cartan orbital count: the diagonal Cartan fiber at `λ = (2, 0)` in
`GL_2(ℚ_[2])` has cardinality `2 ^ 2 = 4`. -/
theorem padicTwo_cartan_orbital_card :
    Nat.card
      (unipotentOrbitalSet ℤ_[2] ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
        (uniformizerDiag ℚ_[2] (@PadicInt.irreducible_p 2 ⟨Nat.prime_two⟩)
          (2 • minisculeCoweight 2 1))
        (2 • minisculeCoweight 2 1)) = 4 := by
  have hPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let finInst : Finite (ℤ_[2] ⧸ IsLocalRing.maximalIdeal ℤ_[2]) :=
    Finite.of_equiv (ZMod 2) (@PadicInt.residueField 2 hPrime).symm.toEquiv
  have hanti : Antitone (2 • minisculeCoweight 2 1) := by
    intro i j hij
    change (2 : ℤ) * minisculeCoweight 2 1 j ≤ (2 : ℤ) * minisculeCoweight 2 1 i
    exact mul_le_mul_of_nonneg_left (antitone_minisculeCoweight 2 1 hij) (by norm_num)
  have hw : (weylDoubleSum (2 • minisculeCoweight 2 1)).toNat = 2 := by decide
  have hres : residueCard ℤ_[2] = 2 :=
    (Nat.card_congr (@PadicInt.residueField 2 hPrime).toEquiv).trans (Nat.card_zmod 2)
  have hc := @natCard_unipotentOrbitalSet_cartan ℤ_[2] ℚ_[2] _ _ _ finInst _ _ _ _
    (@PadicInt.irreducible_p 2 hPrime) 2 (2 • minisculeCoweight 2 1) hanti
  rw [hw, hres] at hc
  exact hc

/-- Concrete `3`-adic rank-`2` Cartan orbital count: the diagonal Cartan fiber at `λ = (2, 0)` in
`GL_2(ℚ_[3])` has cardinality `3 ^ 2 = 9`. -/
theorem padicThree_cartan_orbital_card :
    Nat.card
      (unipotentOrbitalSet ℤ_[3] ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
        (uniformizerDiag ℚ_[3] (@PadicInt.irreducible_p 3 ⟨Nat.prime_three⟩)
          (2 • minisculeCoweight 2 1))
        (2 • minisculeCoweight 2 1)) = 9 := by
  have hPrime : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let finInst : Finite (ℤ_[3] ⧸ IsLocalRing.maximalIdeal ℤ_[3]) :=
    Finite.of_equiv (ZMod 3) (@PadicInt.residueField 3 hPrime).symm.toEquiv
  have hanti : Antitone (2 • minisculeCoweight 2 1) := by
    intro i j hij
    change (2 : ℤ) * minisculeCoweight 2 1 j ≤ (2 : ℤ) * minisculeCoweight 2 1 i
    exact mul_le_mul_of_nonneg_left (antitone_minisculeCoweight 2 1 hij) (by norm_num)
  have hw : (weylDoubleSum (2 • minisculeCoweight 2 1)).toNat = 2 := by decide
  have hres : residueCard ℤ_[3] = 3 :=
    (Nat.card_congr (@PadicInt.residueField 3 hPrime).toEquiv).trans (Nat.card_zmod 3)
  have hc := @natCard_unipotentOrbitalSet_cartan ℤ_[3] ℚ_[3] _ _ _ finInst _ _ _ _
    (@PadicInt.irreducible_p 3 hPrime) 2 (2 • minisculeCoweight 2 1) hanti
  rw [hw, hres] at hc
  exact hc

end SphericalHecke
