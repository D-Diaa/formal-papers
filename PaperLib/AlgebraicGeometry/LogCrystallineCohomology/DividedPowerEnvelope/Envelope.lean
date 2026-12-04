module

public import PaperLib.AlgebraicGeometry.LogCrystallineCohomology.DividedPowerEnvelope.Augmentation

/-!
# Berthelot's Universal Divided Power Envelope

Building on sub-divided-power closure (`DividedPowers.dpClosureIdeal`) and the canonical divided
powers on `DividedPowerAlgebra.augmentationIdeal`, this module constructs Berthelot's universal
divided-power envelope `DividedPowers.DPEnvelope hI J` of an ideal `J ⊆ B` relative to a
divided-power ring `(A, I, hI)`.

It establishes the descended divided-power structure `DPEnvelope.dividedPowers` on
`DPEnvelope.dpIdeal hI J`, identifies the quotient `DPEnvelope hI J ⧸ DPEnvelope.dpIdeal hI J`
with `B ⧸ J`, proves the universal property (`DPEnvelope.lift`, `DPEnvelope.liftEquiv`,
`DPEnvelope.liftAlgHom`), and establishes split retraction and idempotence
(`DPEnvelope.retractionAlgHom`, `DPEnvelope.equivOfIsDPMorphism`, `DPEnvelope.equivOfMapEq`,
`DPEnvelope.selfEquiv`).

## Main declarations

- `DividedPowers.dpEnvelopeRelIdeal`, `DividedPowers.envelopeQuotIdeal`,
  `DividedPowers.DPEnvelope`: generating relation ideal, sub-divided-power quotient ideal, and
  Berthelot's universal divided-power envelope `D_{B, γ_A}(J)`.
- `DividedPowers.DPEnvelope.mk`, `DividedPowers.DPEnvelope.dpIdeal`,
  `DividedPowers.DPEnvelope.dividedPowers`, `DividedPowers.DPEnvelope.isDPMorphism_mk`,
  `DividedPowers.DPEnvelope.isDPMorphism_algebraMap_A`,
  `DividedPowers.DPEnvelope.dpIdeal_eq_span_dpow`: canonical quotient projection, divided-power
  ideal, descended divided-power structure, and divided-power generation.
- `DividedPowers.DPEnvelope.quotientDpIdealEquiv`: canonical `B`-algebra isomorphism
  `(DPEnvelope hI J ⧸ dpIdeal hI J) ≃ₐ[B] (B ⧸ J)`.
- `DividedPowers.DPEnvelope.lift`, `DividedPowers.DPEnvelope.liftEquiv`,
  `DividedPowers.DPEnvelope.liftAlgHom`: universal property and bundled adjunction equivalence of
  Berthelot's divided-power envelope.
- `DividedPowers.DPEnvelope.retractionAlgHom`,
  `DividedPowers.DPEnvelope.injective_algebraMap_of_isDPMorphism`,
  `DividedPowers.DPEnvelope.equivOfIsDPMorphism`, `DividedPowers.DPEnvelope.equivOfMapEq`,
  `DividedPowers.DPEnvelope.selfEquiv`: split retraction and idempotence.
-/

public section

namespace DividedPowers

section EnvelopeConstruction
variable {A : Type*} [CommRing A] {I : Ideal A} (hI : DividedPowers I)
variable {B : Type*} [CommRing B] [Algebra A B] (J : Ideal B)

/-- Generating relation ideal `K₀ ⊆ Γ_B(J)` for Berthelot's divided-power envelope. -/
noncomputable def dpEnvelopeRelIdeal : Ideal (DividedPowerAlgebra B J) :=
  Ideal.span
    ({ z | ∃ x : J, DividedPowerAlgebra.dp B 1 x -
        algebraMap B (DividedPowerAlgebra B J) (x : B) = z } ∪
     { z | ∃ a : A, a ∈ I ∧ ∃ haJ : algebraMap A B a ∈ J, ∃ n : ℕ, n ≠ 0 ∧
        DividedPowerAlgebra.dp B n ⟨algebraMap A B a, haJ⟩ -
          algebraMap A (DividedPowerAlgebra B J) (hI.dpow n a) = z })

/-- Definitional expansion of `dpEnvelopeRelIdeal hI J`. -/
theorem dpEnvelopeRelIdeal_def :
    dpEnvelopeRelIdeal hI J =
      Ideal.span
        ({ z | ∃ x : J, DividedPowerAlgebra.dp B 1 x -
            algebraMap B (DividedPowerAlgebra B J) (x : B) = z } ∪
         { z | ∃ a : A, a ∈ I ∧ ∃ haJ : algebraMap A B a ∈ J, ∃ n : ℕ, n ≠ 0 ∧
            DividedPowerAlgebra.dp B n ⟨algebraMap A B a, haJ⟩ -
              algebraMap A (DividedPowerAlgebra B J) (hI.dpow n a) = z }) := by rfl

/-- Quotient ideal `dpClosureIdeal δ (dpEnvelopeRelIdeal hI J) ⊆ Γ_B(J)` for Berthelot's
envelope. -/
noncomputable def envelopeQuotIdeal : Ideal (DividedPowerAlgebra B J) :=
  dpClosureIdeal (DividedPowerAlgebra.augmentationDividedPowers B J) (dpEnvelopeRelIdeal hI J)

/-- Definitional expansion of `envelopeQuotIdeal hI J`. -/
theorem envelopeQuotIdeal_def :
    envelopeQuotIdeal hI J =
      dpClosureIdeal (DividedPowerAlgebra.augmentationDividedPowers B J)
        (dpEnvelopeRelIdeal hI J) := by rfl

/-- Berthelot's universal divided-power envelope `D_{B, γ_A}(J)` of an ideal `J ⊆ B` relative to
`(A, I, hI)`, defined as the quotient `Γ_B(J) ⧸ envelopeQuotIdeal hI J`. -/
@[expose] noncomputable def DPEnvelope : Type _ :=
  DividedPowerAlgebra B J ⧸ envelopeQuotIdeal hI J

/-- Commutative ring structure on `DPEnvelope hI J`. -/
noncomputable instance instCommRingDPEnvelope : CommRing (DPEnvelope hI J) :=
  Ideal.Quotient.commRing (envelopeQuotIdeal hI J)

/-- Algebra structure on `DPEnvelope hI J` over any commutative semiring acting on `Γ_B(J)`. -/
noncomputable instance instAlgebraDPEnvelope {R₀ : Type*} [CommSemiring R₀]
    [Algebra R₀ (DividedPowerAlgebra B J)] :
    Algebra R₀ (DPEnvelope hI J) :=
  Ideal.Quotient.algebra R₀

/-- Scalar tower compatibility on `DPEnvelope hI J` (in particular `IsScalarTower A B`). -/
instance instIsScalarTowerDPEnvelope {R₀ S₀ : Type*} [CommSemiring R₀] [CommSemiring S₀]
    [SMul R₀ S₀] [Algebra R₀ (DividedPowerAlgebra B J)] [Algebra S₀ (DividedPowerAlgebra B J)]
    [IsScalarTower R₀ S₀ (DividedPowerAlgebra B J)] :
    IsScalarTower R₀ S₀ (DPEnvelope hI J) :=
  Ideal.Quotient.isScalarTower R₀ S₀ (envelopeQuotIdeal hI J)

namespace DPEnvelope

/-- The canonical quotient `B`-algebra homomorphism `π : Γ_B(J) →ₐ[B] D_{B, γ_A}(J)`. -/
noncomputable def mk : DividedPowerAlgebra B J →ₐ[B] DPEnvelope hI J :=
  Ideal.Quotient.mkₐ B (envelopeQuotIdeal hI J)

/-- The canonical quotient homomorphism `DPEnvelope.mk hI J` is surjective. -/
theorem mk_surjective : Function.Surjective (DPEnvelope.mk hI J) := Ideal.Quotient.mk_surjective

/-- The kernel of `DPEnvelope.mk hI J` is `envelopeQuotIdeal hI J`. -/
theorem ker_mk : RingHom.ker (mk hI J).toRingHom = envelopeQuotIdeal hI J := Ideal.mk_ker

/-- In `DPEnvelope hI J`, the quotient class of `dp B 1 x` equals `algebraMap B _ (x : B)`. -/
@[simp, grind =]
theorem mk_dp_one (x : J) :
    mk hI J (DividedPowerAlgebra.dp B 1 x) = algebraMap B (DPEnvelope hI J) (x : B) :=
  Ideal.Quotient.eq.mpr (le_dpClosureIdeal _ _ (Ideal.subset_span (Or.inl ⟨x, rfl⟩)))

/-- For `a ∈ I` with `algebraMap A B a ∈ J` and `n ≠ 0`,
`mk hI J (dp B n ⟨algebraMap A B a, haJ⟩)` equals
`algebraMap A (DPEnvelope hI J) (hI.dpow n a)`. -/
theorem mk_dp_algebraMap {a : A} (ha : a ∈ I) (haJ : algebraMap A B a ∈ J) {n : ℕ} (hn : n ≠ 0) :
    mk hI J (DividedPowerAlgebra.dp B n ⟨algebraMap A B a, haJ⟩) =
      algebraMap A (DPEnvelope hI J) (hI.dpow n a) :=
  Ideal.Quotient.eq.mpr
    (le_dpClosureIdeal _ _ (Ideal.subset_span (Or.inr ⟨a, ha, haJ, n, hn, rfl⟩)))

/-- The canonical divided-power ideal `J̄ = π(Γ_B(J)₊)` inside `DPEnvelope hI J`. -/
noncomputable def dpIdeal : Ideal (DPEnvelope hI J) :=
  (DividedPowerAlgebra.augmentationIdeal B J).map (Ideal.Quotient.mk (envelopeQuotIdeal hI J))

/-- Definitional expansion of `dpIdeal hI J` as the image of `augmentationIdeal B J` under
`mk hI J`. -/
theorem dpIdeal_def :
    dpIdeal hI J = (DividedPowerAlgebra.augmentationIdeal B J).map (mk hI J).toRingHom := by rfl

/-- The descended divided-power structure `δ̄` on `DPEnvelope.dpIdeal hI J`. -/
noncomputable def dividedPowers : DividedPowers (dpIdeal hI J) :=
  dpClosureQuotientDividedPowers (DividedPowerAlgebra.augmentationDividedPowers B J)
    (dpEnvelopeRelIdeal hI J)

/-- The quotient map `DPEnvelope.mk hI J` is a divided-power morphism. -/
theorem isDPMorphism_mk :
    (DividedPowerAlgebra.augmentationDividedPowers B J).IsDPMorphism (dividedPowers hI J)
      (mk hI J).toRingHom :=
  isDPMorphism_quotient_mk_dpClosureIdeal (DividedPowerAlgebra.augmentationDividedPowers B J)
    (dpEnvelopeRelIdeal hI J)

/-- Evaluating `dividedPowers hI J` on `mk hI J z` for `z ∈ augmentationIdeal B J` agrees with
the quotient image of `(augmentationDividedPowers B J).dpow n z`. -/
@[simp, grind =]
theorem dpow_mk {z : DividedPowerAlgebra B J}
    (hz : z ∈ DividedPowerAlgebra.augmentationIdeal B J) (n : ℕ) :
    (dividedPowers hI J).dpow n (mk hI J z) =
      mk hI J ((DividedPowerAlgebra.augmentationDividedPowers B J).dpow n z) :=
  dpClosureQuotientDividedPowers_dpow_mk (DividedPowerAlgebra.augmentationDividedPowers B J)
    (dpEnvelopeRelIdeal hI J) hz n

/-- The canonical `B`-algebra map sends `J` into `DPEnvelope.dpIdeal hI J`. -/
theorem mem_dpIdeal_algebraMap {x : B} (hx : x ∈ J) :
    algebraMap B (DPEnvelope hI J) x ∈ dpIdeal hI J := by
  let xJ : J := ⟨x, hx⟩
  have hmap : mk hI J (DividedPowerAlgebra.dp B 1 xJ) ∈ dpIdeal hI J :=
    Ideal.mem_map_of_mem (mk hI J).toRingHom
      (@DividedPowerAlgebra.dp_mem_augmentationIdeal B J _ _ _ 1 one_ne_zero xJ)
  rwa [mk_dp_one hI J xJ] at hmap

/-- The extended ideal `J.map (algebraMap B (DPEnvelope hI J))` lies in `dpIdeal hI J`. -/
theorem map_algebraMap_le_dpIdeal : J.map (algebraMap B (DPEnvelope hI J)) ≤ dpIdeal hI J :=
  Ideal.map_le_iff_le_comap.mpr fun _ hx ↦ mem_dpIdeal_algebraMap hI J hx

/-- For every `x ∈ J` and `n : ℕ`, `(dividedPowers hI J).dpow n (algebraMap B _ x)` equals
`mk hI J (dp B n ⟨x, hx⟩)`. -/
@[simp, grind =]
theorem dpow_algebraMap {x : B} (hx : x ∈ J) (n : ℕ) :
    (dividedPowers hI J).dpow n (algebraMap B (DPEnvelope hI J) x) =
      mk hI J (DividedPowerAlgebra.dp B n ⟨x, hx⟩) := by
  rw [← mk_dp_one hI J ⟨x, hx⟩,
    dpow_mk hI J (@DividedPowerAlgebra.dp_mem_augmentationIdeal B J _ _ _ 1 one_ne_zero ⟨x, hx⟩) n,
    DividedPowerAlgebra.augmentationDividedPowers_dp_one]

/-- When `φ(I) ⊆ J`, `algebraMap A (DPEnvelope hI J)` is a divided-power morphism. -/
theorem isDPMorphism_algebraMap_A {hI : DividedPowers I} {J : Ideal B}
    (hIJ : I.map (algebraMap A B) ≤ J) :
    hI.IsDPMorphism (dividedPowers hI J) (algebraMap A (DPEnvelope hI J)) := by
  rw [isDPMorphism_iff]
  refine ⟨Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ?_, fun n hn a ha ↦ ?_⟩
  · rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A B (DPEnvelope hI J)]
    exact mem_dpIdeal_algebraMap hI J (hIJ (Ideal.mem_map_of_mem (algebraMap A B) ha))
  · have haJ : algebraMap A B a ∈ J := hIJ (Ideal.mem_map_of_mem (algebraMap A B) ha)
    rw [IsScalarTower.algebraMap_apply A B (DPEnvelope hI J) a, dpow_algebraMap hI J haJ n,
      mk_dp_algebraMap hI J ha haJ hn]

/-- `dpIdeal hI J` is generated as a sub-divided-power ideal by `algebraMap B _ '' J`. -/
theorem dpIdeal_eq_span_dpow :
    (SubDPIdeal.span (dividedPowers hI J)
      (algebraMap B (DPEnvelope hI J) '' (J : Set B))).carrier = dpIdeal hI J := by
  let S : Set (DPEnvelope hI J) := algebraMap B (DPEnvelope hI J) '' (J : Set B)
  have hsub : S ⊆ (dpIdeal hI J : Set _) := by
    rintro _ ⟨x, hx, rfl⟩; exact mem_dpIdeal_algebraMap hI J hx
  refine le_antisymm (SubDPIdeal.span (dividedPowers hI J) S).isSubideal ?_
  rw [SubDPIdeal.span_carrier_eq_dpow_span (dividedPowers hI J) hsub]
  let T : Ideal (DPEnvelope hI J) :=
    Ideal.span {y | ∃ (n : ℕ) (_ : n ≠ 0) (x : DPEnvelope hI J) (_ : x ∈ S),
      y = (dividedPowers hI J).dpow n x}
  change dpIdeal hI J ≤ T
  rw [dpIdeal_def, Ideal.map_le_iff_le_comap, DividedPowerAlgebra.augmentationIdeal_eq_span,
    Ideal.span_le]
  rintro _ ⟨n, x, hn, rfl⟩; rw [SetLike.mem_coe, Ideal.mem_comap]
  change mk hI J (DividedPowerAlgebra.dp B n x) ∈ T; rw [← dpow_algebraMap hI J x.2 n]
  exact Ideal.subset_span ⟨n, hn, algebraMap B (DPEnvelope hI J) x, ⟨x, x.2, rfl⟩, rfl⟩

/-- Canonical `B`-algebra isomorphism `(DPEnvelope hI J ⧸ dpIdeal hI J) ≃ₐ[B] (B ⧸ J)` induced by
the augmentation of `Γ_B(J)`, whenever `I.map (algebraMap A B) ≤ J`. -/
noncomputable def quotientDpIdealEquiv (hIJ : I.map (algebraMap A B) ≤ J) :
    (DPEnvelope hI J ⧸ dpIdeal hI J) ≃ₐ[B] (B ⧸ J) := by
  let ε : DividedPowerAlgebra B J →ₐ[B] B ⧸ J :=
    (Ideal.Quotient.mkₐ B J).comp (DividedPowerAlgebra.augmentation B J)
  have hε_ker : envelopeQuotIdeal hI J ≤ RingHom.ker ε.toRingHom := by
    rw [envelopeQuotIdeal_def, dpClosureIdeal_def]
    refine sup_le (Ideal.span_le.mpr ?_) fun u hu ↦ ?_
    · rintro _ (⟨x, rfl⟩ | ⟨a, ha, haJ, n, hn, rfl⟩)
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, AlgHom.commutes]
        change Ideal.Quotient.mk J
            (DividedPowerAlgebra.augmentation B J (DividedPowerAlgebra.dp B 1 x)) -
          Ideal.Quotient.mk J (x : B) = 0
        rw [DividedPowerAlgebra.augmentation_dp_of_ne_zero one_ne_zero, map_zero, zero_sub,
          neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact x.2
      · rw [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          map_sub, IsScalarTower.algebraMap_apply A B (DividedPowerAlgebra B J), AlgHom.commutes]
        change Ideal.Quotient.mk J
            (DividedPowerAlgebra.augmentation B J
              (DividedPowerAlgebra.dp B n ⟨algebraMap A B a, haJ⟩)) -
          Ideal.Quotient.mk J (algebraMap A B (hI.dpow n a)) = 0
        rw [DividedPowerAlgebra.augmentation_dp_of_ne_zero hn, map_zero, zero_sub,
          neg_eq_zero, Ideal.Quotient.eq_zero_iff_mem]
        exact hIJ (Ideal.mem_map_of_mem (algebraMap A B) (hI.dpow_mem hn ha))
    · have haug : u ∈ DividedPowerAlgebra.augmentationIdeal B J :=
        (SubDPIdeal.span _ _).isSubideal hu
      rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change Ideal.Quotient.mk J (DividedPowerAlgebra.augmentation B J u) = 0
      rw [DividedPowerAlgebra.mem_augmentationIdeal.mp haug, map_zero]
  let εBar : DPEnvelope hI J →ₐ[B] B ⧸ J :=
    Ideal.Quotient.liftₐ (envelopeQuotIdeal hI J) ε fun _ hz ↦ RingHom.mem_ker.mp (hε_ker hz)
  have hεBar_dp : ∀ w ∈ dpIdeal hI J, εBar w = 0 := fun w hw ↦ RingHom.mem_ker.mp <| by
    refine (Ideal.map_le_iff_le_comap.mpr fun z hz ↦ ?_) hw
    change ε z = 0
    change Ideal.Quotient.mk J (DividedPowerAlgebra.augmentation B J z) = 0
    rw [DividedPowerAlgebra.mem_augmentationIdeal.mp hz, map_zero]
  let toFunAlg : (DPEnvelope hI J ⧸ dpIdeal hI J) →ₐ[B] (B ⧸ J) :=
    Ideal.Quotient.liftₐ (dpIdeal hI J) εBar hεBar_dp
  let invFunAlg : (B ⧸ J) →ₐ[B] (DPEnvelope hI J ⧸ dpIdeal hI J) :=
    Ideal.Quotient.liftₐ J (Algebra.ofId B (DPEnvelope hI J ⧸ dpIdeal hI J)) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_dpIdeal_algebraMap hI J hx)
  refine AlgEquiv.ofAlgHom toFunAlg invFunAlg (AlgHom.ext fun q ↦ ?_) (AlgHom.ext fun q ↦ ?_)
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    change toFunAlg (invFunAlg (algebraMap B (B ⧸ J) b)) = algebraMap B (B ⧸ J) b
    rw [AlgHom.commutes, AlgHom.commutes]
  · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨z, rfl⟩ := mk_surjective hI J w
    set b : B := DividedPowerAlgebra.augmentation B J z
    have hsub : z - algebraMap B _ b ∈ DividedPowerAlgebra.augmentationIdeal B J := by
      rw [DividedPowerAlgebra.mem_augmentationIdeal, map_sub, AlgHom.commutes,
        Algebra.algebraMap_self, RingHom.id_apply, sub_self]
    have hq_eq : Ideal.Quotient.mk (dpIdeal hI J) (mk hI J z) =
        algebraMap B (DPEnvelope hI J ⧸ dpIdeal hI J) b := by
      change Ideal.Quotient.mk (dpIdeal hI J) (mk hI J z) =
        Ideal.Quotient.mk (dpIdeal hI J) (algebraMap B (DPEnvelope hI J) b)
      rw [← sub_eq_zero, ← map_sub, ← AlgHom.commutes (mk hI J) b, ← map_sub,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem (mk hI J).toRingHom hsub
    rw [hq_eq]
    change invFunAlg (toFunAlg (algebraMap B (DPEnvelope hI J ⧸ dpIdeal hI J) b)) =
      algebraMap B (DPEnvelope hI J ⧸ dpIdeal hI J) b
    rw [AlgHom.commutes, AlgHom.commutes]

/-- Evaluating `quotientDpIdealEquiv` on the class of `mk hI J z` extracts the augmentation of `z`
modulo `J`. -/
@[simp, grind =]
theorem quotientDpIdealEquiv_mk_mk (hIJ : I.map (algebraMap A B) ≤ J)
    (z : DividedPowerAlgebra B J) :
    quotientDpIdealEquiv hI J hIJ (Ideal.Quotient.mk (dpIdeal hI J) (mk hI J z)) =
      Ideal.Quotient.mk J (DividedPowerAlgebra.augmentation B J z) := by rfl

/-- Evaluating `quotientDpIdealEquiv` on the class of `algebraMap B (DPEnvelope hI J) b` yields
`Ideal.Quotient.mk J b`. -/
theorem quotientDpIdealEquiv_mk_algebraMap (hIJ : I.map (algebraMap A B) ≤ J) (b : B) :
    quotientDpIdealEquiv hI J hIJ
        (Ideal.Quotient.mk (dpIdeal hI J) (algebraMap B (DPEnvelope hI J) b)) =
      Ideal.Quotient.mk J b :=
  (quotientDpIdealEquiv hI J hIJ).commutes b

/-- The inverse `(quotientDpIdealEquiv hI J hIJ).symm` sends `Ideal.Quotient.mk J b` to the
class of `algebraMap B (DPEnvelope hI J) b` modulo `dpIdeal hI J`. -/
@[simp, grind =]
theorem quotientDpIdealEquiv_symm_mk (hIJ : I.map (algebraMap A B) ≤ J) (b : B) :
    (quotientDpIdealEquiv hI J hIJ).symm (Ideal.Quotient.mk J b) =
      Ideal.Quotient.mk (dpIdeal hI J) (algebraMap B (DPEnvelope hI J) b) :=
  (quotientDpIdealEquiv hI J hIJ).symm.commutes b

section UniversalProperty
variable {hI J}
variable {C : Type*} [CommRing C] [Algebra A C] {L : Ideal C}

private noncomputable def liftGamma (hL : DividedPowers L) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) :
    DividedPowerAlgebra B J →+* C :=
  let instAlgBC : Algebra B C := g.toRingHom.toAlgebra
  (@DividedPowerAlgebra.lift B J _ _ _ C _ instAlgBC L hL
    ((@Algebra.linearMap B C _ _ instAlgBC).comp J.subtype)
    fun x ↦ hgJ (Ideal.mem_map_of_mem g.toRingHom x.2)).toRingHom

variable (hL : DividedPowers L)

private lemma liftGamma_algebraMap_B (g : B →ₐ[A] C) (hgJ : J.map g.toRingHom ≤ L) (b : B) :
    liftGamma hL g hgJ (algebraMap B (DividedPowerAlgebra B J) b) = g b := by
  let instAlgBC : Algebra B C := g.toRingHom.toAlgebra
  exact (@DividedPowerAlgebra.lift B J _ _ _ C _ instAlgBC L hL
    ((@Algebra.linearMap B C _ _ instAlgBC).comp J.subtype)
    fun x ↦ hgJ (Ideal.mem_map_of_mem g.toRingHom x.2)).commutes b

private lemma liftGamma_dp (g : B →ₐ[A] C) (hgJ : J.map g.toRingHom ≤ L) (n : ℕ) (x : J) :
    liftGamma hL g hgJ (DividedPowerAlgebra.dp B n x) = hL.dpow n (g (x : B)) := by
  let instAlgBC : Algebra B C := g.toRingHom.toAlgebra
  exact @DividedPowerAlgebra.lift_apply_dp B J _ _ _ C _ instAlgBC L hL
    ((@Algebra.linearMap B C _ _ instAlgBC).comp J.subtype)
    (fun x ↦ hgJ (Ideal.mem_map_of_mem g.toRingHom x.2)) n x

private lemma isDPMorphism_liftGamma (g : B →ₐ[A] C) (hgJ : J.map g.toRingHom ≤ L) :
    (DividedPowerAlgebra.augmentationDividedPowers B J).IsDPMorphism hL (liftGamma hL g hgJ) := by
  let instAlgBC : Algebra B C := g.toRingHom.toAlgebra
  exact @DividedPowerAlgebra.isDPMorphism_lift B J _ _ _ C _ instAlgBC L hL
    ((@Algebra.linearMap B C _ _ instAlgBC).comp J.subtype)
    (fun x ↦ hgJ (Ideal.mem_map_of_mem g.toRingHom x.2))

private lemma envelopeQuotIdeal_le_ker_liftGamma (hAC : hI.IsDPMorphism hL (algebraMap A C))
    (g : B →ₐ[A] C) (hgJ : J.map g.toRingHom ≤ L) :
    envelopeQuotIdeal hI J ≤ RingHom.ker (liftGamma hL g hgJ) := by
  refine dpClosureIdeal_le_ker (DividedPowerAlgebra.augmentationDividedPowers B J)
    (dpEnvelopeRelIdeal hI J) hL (isDPMorphism_liftGamma hL g hgJ) ?_
  have hgA : ∀ r : A, liftGamma hL g hgJ (algebraMap A (DividedPowerAlgebra B J) r) =
      algebraMap A C r := fun r ↦ by
    rw [IsScalarTower.algebraMap_apply A B (DividedPowerAlgebra B J) r, liftGamma_algebraMap_B,
      g.commutes]
  rw [dpEnvelopeRelIdeal_def, Ideal.span_le]
  rintro z (⟨x, rfl⟩ | ⟨a, ha, haJ, n, hn, rfl⟩)
  · have hgx : g (x : B) ∈ L := hgJ (Ideal.mem_map_of_mem g.toRingHom x.2)
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, liftGamma_dp, liftGamma_algebraMap_B,
      hL.dpow_one hgx, sub_self]
  · have hga : g (algebraMap A B a) = algebraMap A C a := g.commutes a
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, liftGamma_dp, hgA, hga,
      hAC.dpow_comp a ha, sub_self]

/-- Universal property of `DPEnvelope hI J`: unique divided-power `A`-algebra morphism
`DPEnvelope hI J →ₐ[A] C` extending `g : B →ₐ[A] C` with `J.map g ≤ L`. -/
noncomputable def lift (hAC : hI.IsDPMorphism hL (algebraMap A C)) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) :
    DPEnvelope hI J →ₐ[A] C :=
  { Ideal.Quotient.lift (envelopeQuotIdeal hI J) (liftGamma hL g hgJ)
      fun _ hz ↦ RingHom.mem_ker.mp (envelopeQuotIdeal_le_ker_liftGamma hL hAC g hgJ hz) with
    commutes' := fun a ↦ by
      rw [IsScalarTower.algebraMap_apply A B (DPEnvelope hI J) a]
      change liftGamma hL g hgJ (algebraMap B (DividedPowerAlgebra B J) (algebraMap A B a)) = _
      rw [liftGamma_algebraMap_B, g.commutes] }

/-- `DPEnvelope.lift` extends `g` along `algebraMap B (DPEnvelope hI J)`. -/
@[simp, grind =]
theorem lift_algebraMap (hAC : hI.IsDPMorphism hL (algebraMap A C)) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) (b : B) :
    lift hL hAC g hgJ (algebraMap B (DPEnvelope hI J) b) = g b :=
  liftGamma_algebraMap_B hL g hgJ b

/-- On the quotient class of `dp B n x`, `DPEnvelope.lift` evaluates to `hL.dpow n (g (x : B))`. -/
@[simp, grind =]
theorem lift_mk_dp (hAC : hI.IsDPMorphism hL (algebraMap A C)) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) (n : ℕ) (x : J) :
    lift hL hAC g hgJ (mk hI J (DividedPowerAlgebra.dp B n x)) = hL.dpow n (g (x : B)) :=
  liftGamma_dp hL g hgJ n x

/-- Precomposing `DPEnvelope.lift` with `IsScalarTower.toAlgHom A B (DPEnvelope hI J)` recovers
`g`. -/
@[simp]
theorem lift_comp_toAlgHom (hAC : hI.IsDPMorphism hL (algebraMap A C)) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) :
    (lift hL hAC g hgJ).comp (IsScalarTower.toAlgHom A B (DPEnvelope hI J)) = g :=
  AlgHom.ext (lift_algebraMap hL hAC g hgJ)

/-- `DPEnvelope.lift` is a divided-power morphism. -/
theorem isDPMorphism_lift (hAC : hI.IsDPMorphism hL (algebraMap A C)) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) :
    (dividedPowers hI J).IsDPMorphism hL (lift hL hAC g hgJ).toRingHom :=
  IsDPMorphism.of_comp (DividedPowerAlgebra.augmentationDividedPowers B J)
    (dividedPowers hI J) hL (mk hI J).toRingHom (lift hL hAC g hgJ).toRingHom
    (dpIdeal_def hI J) (isDPMorphism_mk hI J) (isDPMorphism_liftGamma hL g hgJ)

/-- Uniqueness of `DPEnvelope.lift`: any divided-power `A`-algebra morphism extending `g` equals
`lift hL hAC g hgJ`. -/
theorem lift_unique (hAC : hI.IsDPMorphism hL (algebraMap A C)) (g : B →ₐ[A] C)
    (hgJ : J.map g.toRingHom ≤ L) {f : DPEnvelope hI J →ₐ[A] C}
    (hf : (dividedPowers hI J).IsDPMorphism hL f.toRingHom)
    (hfg : ∀ b : B, f (algebraMap B (DPEnvelope hI J) b) = g b) :
    f = lift hL hAC g hgJ := by
  ext z; obtain ⟨w, rfl⟩ := mk_surjective hI J z
  induction w using DividedPowerAlgebra.induction_on with
  | C b =>
    change f (algebraMap B (DPEnvelope hI J) b) =
      lift hL hAC g hgJ (algebraMap B (DPEnvelope hI J) b)
    rw [hfg, lift_algebraMap]
  | add u v hu hv => rw [map_add, map_add, map_add, hu, hv]
  | dp u n x hu =>
    rw [map_mul, map_mul, map_mul, hu]
    refine congrArg (lift hL hAC g hgJ (mk hI J u) * ·) ?_
    rw [lift_mk_dp, ← dpow_algebraMap hI J x.2 n]
    have hmap : f ((dividedPowers hI J).dpow n (algebraMap B (DPEnvelope hI J) (x : B))) =
        hL.dpow n (f (algebraMap B (DPEnvelope hI J) (x : B))) :=
      hf.map_dpow (n := n) (mem_dpIdeal_algebraMap hI J x.2)
    rw [hmap, hfg]

variable (hI J) in
/-- Bundled universal equivalence (`liftEquiv`) of Berthelot's divided-power envelope. -/
noncomputable def liftEquiv (hAC : hI.IsDPMorphism hL (algebraMap A C)) :
    { f : DPEnvelope hI J →ₐ[A] C //
        (dividedPowers hI J).IsDPMorphism hL (f : DPEnvelope hI J →+* C) } ≃
      { g : B →ₐ[A] C // J.map (g : B →+* C) ≤ L } where
  toFun f := ⟨f.1.comp (IsScalarTower.toAlgHom A B (DPEnvelope hI J)),
    Ideal.map_le_iff_le_comap.mpr fun _ hx ↦
      f.2.ideal_comp (Ideal.mem_map_of_mem (f.1 : DPEnvelope hI J →+* C)
        (mem_dpIdeal_algebraMap hI J hx))⟩
  invFun g := ⟨lift hL hAC g.1 g.2, isDPMorphism_lift hL hAC g.1 g.2⟩
  left_inv f := Subtype.ext (lift_unique hL hAC
    (f.1.comp (IsScalarTower.toAlgHom A B (DPEnvelope hI J)))
    (Ideal.map_le_iff_le_comap.mpr fun _ hx ↦
      f.2.ideal_comp (Ideal.mem_map_of_mem (f.1 : DPEnvelope hI J →+* C)
        (mem_dpIdeal_algebraMap hI J hx)))
    f.2 fun _ ↦ rfl).symm
  right_inv g := Subtype.ext (lift_comp_toAlgHom hL hAC g.1 g.2)

/-- The underlying `A`-algebra map of `liftEquiv hI J hL hAC f` is precomposition of `f` with
`IsScalarTower.toAlgHom A B (DPEnvelope hI J)`. -/
@[simp, grind =]
theorem liftEquiv_apply_coe (hAC : hI.IsDPMorphism hL (algebraMap A C))
    (f : { f : DPEnvelope hI J →ₐ[A] C //
        (dividedPowers hI J).IsDPMorphism hL (f : DPEnvelope hI J →+* C) }) :
    (liftEquiv hI J hL hAC f).1 = f.1.comp (IsScalarTower.toAlgHom A B (DPEnvelope hI J)) := by rfl

/-- The underlying `A`-algebra map of `(liftEquiv hI J hL hAC).symm g` is `lift hL hAC g.1 g.2`. -/
@[simp, grind =]
theorem liftEquiv_symm_apply_coe (hAC : hI.IsDPMorphism hL (algebraMap A C))
    (g : { g : B →ₐ[A] C // J.map (g : B →+* C) ≤ L }) :
    ((liftEquiv hI J hL hAC).symm g).1 = lift hL hAC g.1 g.2 := by rfl

/-- Universal property of `DPEnvelope hI J` for `B`-algebras over `A`. -/
noncomputable def liftAlgHom [Algebra B C] [IsScalarTower A B C]
    (hAC : hI.IsDPMorphism hL (algebraMap A C)) (hBC : J.map (algebraMap B C) ≤ L) :
    DPEnvelope hI J →ₐ[B] C :=
  { (lift hL hAC (IsScalarTower.toAlgHom A B C) hBC).toRingHom with
    commutes' := lift_algebraMap hL hAC (IsScalarTower.toAlgHom A B C) hBC }

/-- On the quotient class of `dp B n x`, `DPEnvelope.liftAlgHom` evaluates to
`hL.dpow n (algebraMap B C (x : B))`. -/
@[simp, grind =]
theorem liftAlgHom_mk_dp [Algebra B C] [IsScalarTower A B C]
    (hAC : hI.IsDPMorphism hL (algebraMap A C)) (hBC : J.map (algebraMap B C) ≤ L)
    (n : ℕ) (x : J) :
    liftAlgHom hL hAC hBC (mk hI J (DividedPowerAlgebra.dp B n x)) =
      hL.dpow n (algebraMap B C (x : B)) :=
  lift_mk_dp hL hAC (IsScalarTower.toAlgHom A B C) hBC n x

/-- `DPEnvelope.liftAlgHom` is a divided-power morphism. -/
theorem isDPMorphism_liftAlgHom [Algebra B C] [IsScalarTower A B C]
    (hAC : hI.IsDPMorphism hL (algebraMap A C)) (hBC : J.map (algebraMap B C) ≤ L) :
    (dividedPowers hI J).IsDPMorphism hL (liftAlgHom hL hAC hBC).toRingHom :=
  isDPMorphism_lift hL hAC (IsScalarTower.toAlgHom A B C) hBC

/-- Uniqueness of divided-power `B`-algebra morphisms out of `DPEnvelope hI J`. -/
theorem liftAlgHom_unique [Algebra B C] [IsScalarTower A B C]
    (hAC : hI.IsDPMorphism hL (algebraMap A C)) (hBC : J.map (algebraMap B C) ≤ L)
    {f : DPEnvelope hI J →ₐ[B] C} (hf : (dividedPowers hI J).IsDPMorphism hL f.toRingHom) :
    f = liftAlgHom hL hAC hBC := by
  have hfA := lift_unique hL hAC (IsScalarTower.toAlgHom A B C) hBC (f := f.restrictScalars A) hf
    f.commutes
  ext z; exact AlgHom.congr_fun hfA z

end UniversalProperty

section Idempotence
variable {hI J}

/-- Canonical divided-power `B`-algebra retraction `DPEnvelope hI J →ₐ[B] B` when `J` carries
divided powers `hJ` compatible with `(A, I, hI)`. -/
noncomputable def retractionAlgHom (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B)) :
    DPEnvelope hI J →ₐ[B] B :=
  liftAlgHom hJ hAB (by rw [Algebra.algebraMap_self, Ideal.map_id])

/-- `DPEnvelope.retractionAlgHom hJ hAB` is a divided-power morphism. -/
theorem isDPMorphism_retractionAlgHom (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B)) :
    (dividedPowers hI J).IsDPMorphism hJ (retractionAlgHom hJ hAB).toRingHom :=
  isDPMorphism_liftAlgHom hJ hAB (by rw [Algebra.algebraMap_self, Ideal.map_id])

/-- `retractionAlgHom hJ hAB` retracts `algebraMap B (DPEnvelope hI J)`. -/
@[grind =]
theorem retractionAlgHom_algebraMap (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B)) (b : B) :
    retractionAlgHom hJ hAB (algebraMap B (DPEnvelope hI J) b) = b :=
  (retractionAlgHom hJ hAB).commutes b

/-- When `J` carries compatible divided powers, `algebraMap B (DPEnvelope hI J)` is injective. -/
theorem injective_algebraMap_of_isDPMorphism (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B)) :
    Function.Injective (algebraMap B (DPEnvelope hI J)) :=
  Function.LeftInverse.injective (retractionAlgHom_algebraMap hJ hAB)

/-- Whenever `algebraMap B (DPEnvelope hI J)` is a divided-power morphism for compatible `hJ`, it
is an isomorphism `B ≃ₐ[B] DPEnvelope hI J`. -/
noncomputable def equivOfIsDPMorphism (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B))
    (hBD : hJ.IsDPMorphism (dividedPowers hI J) (algebraMap B (DPEnvelope hI J))) :
    B ≃ₐ[B] DPEnvelope hI J :=
  AlgEquiv.ofAlgHom (Algebra.ofId B (DPEnvelope hI J)) (retractionAlgHom hJ hAB)
    ((liftAlgHom_unique (dividedPowers hI J) (isDPMorphism_algebraMap_A hAB.ideal_comp)
      (map_algebraMap_le_dpIdeal hI J)
      (hBD.comp (dividedPowers hI J) (isDPMorphism_retractionAlgHom hJ hAB))).trans
      (liftAlgHom_unique (dividedPowers hI J) (isDPMorphism_algebraMap_A hAB.ideal_comp)
        (map_algebraMap_le_dpIdeal hI J) (f := AlgHom.id B (DPEnvelope hI J))
        ⟨Ideal.map_le_iff_le_comap.mpr fun _ hz ↦ Ideal.mem_comap.mpr hz, fun _ _ ↦ rfl⟩).symm)
    (AlgHom.ext (retractionAlgHom_algebraMap hJ hAB))

/-- When `J = I B` and `J` carries compatible divided powers `hJ`, `algebraMap B (DPEnvelope hI J)`
is a divided-power morphism. -/
theorem isDPMorphism_algebraMap_B_of_map_eq (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B)) (hIJ_eq : I.map (algebraMap A B) = J) :
    hJ.IsDPMorphism (dividedPowers hI J) (algebraMap B (DPEnvelope hI J)) := by
  refine IsDPMorphism.on_span hJ (dividedPowers hI J) (by rw [← hIJ_eq, Ideal.map]) ?_ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact mem_dpIdeal_algebraMap hI J (hAB.ideal_comp (Ideal.mem_map_of_mem _ ha))
  · rintro n _ ⟨a, ha, rfl⟩
    rw [hAB.dpow_comp (n := n) a ha, ← IsScalarTower.algebraMap_apply A B (DPEnvelope hI J),
      ← IsScalarTower.algebraMap_apply A B (DPEnvelope hI J),
      (isDPMorphism_algebraMap_A hAB.ideal_comp).dpow_comp (n := n) a ha]

/-- Idempotence of Berthelot's divided-power envelope when `J = I B`: `B ≃ₐ[B] DPEnvelope hI J`. -/
noncomputable def equivOfMapEq (hJ : DividedPowers J)
    (hAB : hI.IsDPMorphism hJ (algebraMap A B)) (hIJ_eq : I.map (algebraMap A B) = J) :
    B ≃ₐ[B] DPEnvelope hI J :=
  equivOfIsDPMorphism hJ hAB (isDPMorphism_algebraMap_B_of_map_eq hJ hAB hIJ_eq)

/-- Self-idempotence: `DPEnvelope hJ J` relative to `(B, J, hJ)` itself is `B`-algebra isomorphic
to `B` via `algebraMap B (DPEnvelope hJ J)`. -/
noncomputable def selfEquiv (hJ : DividedPowers J) : B ≃ₐ[B] DPEnvelope hJ J :=
  equivOfMapEq (A := B) (I := J) (hI := hJ) hJ
    ⟨by rw [Algebra.algebraMap_self, Ideal.map_id], fun _ _ ↦ rfl⟩
    (by rw [Algebra.algebraMap_self, Ideal.map_id])

/-- Evaluating `selfEquiv hJ` on `b : B` yields `algebraMap B (DPEnvelope hJ J) b`. -/
@[simp, grind =]
theorem selfEquiv_apply (hJ : DividedPowers J) (b : B) :
    selfEquiv hJ b = algebraMap B (DPEnvelope hJ J) b :=
  Algebra.ofId_apply (R := B) (A := DPEnvelope hJ J) b

/-- `(selfEquiv hJ).symm` retracts `algebraMap B (DPEnvelope hJ J)`. -/
@[grind =]
theorem selfEquiv_symm_algebraMap (hJ : DividedPowers J) (b : B) :
    (selfEquiv hJ).symm (algebraMap B (DPEnvelope hJ J) b) = b := by
  rw [← selfEquiv_apply hJ b]; exact (selfEquiv hJ).symm_apply_apply b

/-- `DPEnvelope.selfEquiv hJ` is a divided-power morphism. -/
theorem isDPMorphism_selfEquiv (hJ : DividedPowers J) :
    hJ.IsDPMorphism (dividedPowers hJ J) (selfEquiv hJ).toRingHom := by
  rw [show (selfEquiv hJ).toRingHom = algebraMap B (DPEnvelope hJ J) from
    RingHom.ext fun b ↦ selfEquiv_apply hJ b]
  exact isDPMorphism_algebraMap_B_of_map_eq (A := B) (I := J) (hI := hJ) hJ
    ⟨by rw [Algebra.algebraMap_self, Ideal.map_id], fun _ _ ↦ rfl⟩
    (by rw [Algebra.algebraMap_self, Ideal.map_id])

/-- `(DPEnvelope.selfEquiv hJ).symm` is a divided-power morphism. -/
theorem isDPMorphism_selfEquiv_symm (hJ : DividedPowers J) :
    (dividedPowers hJ J).IsDPMorphism hJ (selfEquiv hJ).symm.toRingHom := by
  rw [show (selfEquiv hJ).symm.toRingHom =
      (retractionAlgHom (A := B) (I := J) (hI := hJ) hJ
        ⟨by rw [Algebra.algebraMap_self, Ideal.map_id], fun _ _ ↦ rfl⟩).toRingHom from
    RingHom.ext fun _ ↦ rfl]
  exact isDPMorphism_retractionAlgHom (A := B) (I := J) (hI := hJ) hJ
    ⟨by rw [Algebra.algebraMap_self, Ideal.map_id], fun _ _ ↦ rfl⟩

/-- The image of `J` under `selfEquiv hJ` equals `dpIdeal hJ J`. -/
theorem map_selfEquiv_eq_dpIdeal (hJ : DividedPowers J) :
    J.map (selfEquiv hJ).toRingHom = dpIdeal hJ J := by
  refine le_antisymm (isDPMorphism_selfEquiv hJ).ideal_comp fun z hz ↦ ?_
  rw [← (selfEquiv hJ).apply_symm_apply z]
  exact Ideal.mem_map_of_mem _
    ((isDPMorphism_selfEquiv_symm hJ).ideal_comp (Ideal.mem_map_of_mem _ hz))

end Idempotence

end DPEnvelope

end EnvelopeConstruction

end DividedPowers
