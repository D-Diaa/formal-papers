module

public import PaperLib.AlgebraicGeometry.HodgeStructure.NeronSeveri.Transcendental
public import PaperLib.AlgebraicGeometry.HodgeStructure.RosatiInvolution

/-!
# Zarhin's Theorem on Transcendental Endomorphism Fields of K3-Type Hodge Structures

This module formalizes Zarhin's theorem for effective weight-`2` pure Hodge structures of K3 type
(`h^{2, 0}(H) = 1`) equipped with an ample Hodge pairing `(Q, ℓ)`:

1. **Simplicity of the transcendental Hodge substructure**: `T(H) = Hg^1(H)^⊥` is nonzero and is an
   atom both in its intrinsic lattice of rational Hodge substructures and in the ambient lattice
   `RationalHodgeSubstructure hℚ hs`.
2. **Holomorphic `(2, 0)`-eigenvalue embedding**: every `f ∈ End_Hodge(T(H))` acts on the
   one-dimensional holomorphic space `T(H)ℂ ∩ H^{2, 0} = H^{2, 0}` by scalar multiplication by a
   unique complex eigenvalue `zarhinEigenvalue f ∈ ℂ`, assembling into an injective `ℚ`-algebra
   homomorphism `zarhinEigenvalue : End_Hodge(T(H)) →ₐ[ℚ] ℂ`.
3. **Number-field structure and Rosati CM / totally-real dichotomy**: `E = End_Hodge(T(H))` is a
   commutative field whose degree `[E : ℚ]` divides `dim_ℚ T(H)`, the Rosati involution induced by
   `-Q|_{T(H)}` satisfies `λ(f†) = conj(λ(f))`, its fixed subfield `E₀ = {f ∈ E | f† = f}` maps
   into `ℝ`, and either `E₀ = ⊤` (totally real case) or `[E : E₀] = 2` (CM case).

## Main declarations

In `PaperLib.AlgebraicGeometry.HodgeStructure.IsAmpleHodgePairing`:

* `transcendentalEndSubalgebra`: the rational Hodge endomorphism `ℚ`-subalgebra
  `End_Hodge(T(H))` of the transcendental substructure `T(H)`.
* `transcendentalSubstructure_ne_bot_of_hodgeNumber_two_eq_one`,
  `isAtom_top_transcendentalSubstructure`, `isAtom_transcendentalSubstructure`:
  nontriviality and simplicity of `T(H)` in effective weight `2` when `h^{2, 0}(H) = 1`.
* `zarhinEigenvalue`, `rationalMapToComplex_eq_zarhinEigenvalue_smul`,
  `coe_rationalMapToComplex_eq_zarhinEigenvalue_smul`, `eq_zarhinEigenvalue_of_forall_piece_two`,
  `zarhinEigenvalue_injective`: existence, uniqueness, and injectivity of the `(2, 0)`-eigenvalue
  `ℚ`-algebra homomorphism `End_Hodge(T(H)) →ₐ[ℚ] ℂ`.
* `mul_comm_transcendentalEndSubalgebra`, `zarhinField`,
  `finrank_transcendentalEndSubalgebra_dvd_finrank`, `zarhinEigenvalue_rosatiInvolution`,
  `zarhinFixedSubfield`, `zarhinFixedSubfield_def`, `mem_zarhinFixedSubfield_iff`,
  `mem_zarhinFixedSubfield_iff_im_eq_zero`,
  `zarhinEigenvalue_im_eq_zero_of_mem_zarhinFixedSubfield`,
  `exists_real_zarhinEigenvalue_of_mem_zarhinFixedSubfield`,
  `zarhinFixedSubfield_eq_top_or_finrank_eq_two`: commutativity, field structure, degree
  divisibility `[E : ℚ] ∣ dim_ℚ T(H)`, complex-conjugation compatibility of the Rosati
  involution, real spectrum of `E₀`, and the totally real vs. CM dichotomy.

All declarations are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## References

* D. Huybrechts, *Lectures on K3 Surfaces*, Cambridge University Press (2016),
  `doi:10.1017/cbo9781316594193`.
* C. Voisin, *Hodge Theory and Complex Algebraic Geometry I*, Cambridge University Press (2002),
  `doi:10.1017/cbo9780511615344`.
* Yu. G. Zarhin, *Hodge groups of K3 surfaces*, J. Reine Angew. Math. **341** (1983), 193–220,
  `doi:10.1515/crll.1983.341.193`.
-/

public section

open scoped ComplexOrder TensorProduct

namespace PaperLib.AlgebraicGeometry.HodgeStructure

open Module TauCeti TauCeti.Hodge

universe u v w

/-! ### Zarhin's theorem on transcendental endomorphism fields of K3-type Hodge structures -/

section Zarhin

private structure FieldCopy (α : Type*) where
  ofVal ::
  val : α

@[instance_reducible]
private noncomputable def fieldCopyField {E : Type*} [Ring E] [Nontrivial E]
    (hcomm : ∀ a b : E, a * b = b * a) (hunit : ∀ x : E, x ≠ 0 → IsUnit x) :
    Field (FieldCopy E) := by
  classical
  let instCR : CommRing E := { ‹Ring E› with mul_comm := hcomm }
  let instF : Field E := @Field.ofIsUnitOrEqZero E _ instCR fun x ↦
    if hx : x = 0 then Or.inr hx else Or.inl (hunit x hx)
  exact
    { add := fun a b ↦ ⟨a.1 + b.1⟩
      add_assoc := fun a b c ↦ congrArg FieldCopy.ofVal (add_assoc a.1 b.1 c.1)
      zero := ⟨0⟩
      zero_add := fun a ↦ congrArg FieldCopy.ofVal (zero_add a.1)
      add_zero := fun a ↦ congrArg FieldCopy.ofVal (add_zero a.1)
      nsmul := fun n a ↦ ⟨n • a.1⟩
      nsmul_zero := fun a ↦ congrArg FieldCopy.ofVal (zero_smul ℕ a.1)
      nsmul_succ := fun n a ↦ congrArg FieldCopy.ofVal (succ_nsmul a.1 n)
      neg := fun a ↦ ⟨-a.1⟩
      sub := fun a b ↦ ⟨a.1 - b.1⟩
      sub_eq_add_neg := fun a b ↦ congrArg FieldCopy.ofVal (sub_eq_add_neg a.1 b.1)
      zsmul := fun z a ↦ ⟨z • a.1⟩
      zsmul_zero' := fun a ↦ congrArg FieldCopy.ofVal (zero_smul ℤ a.1)
      zsmul_succ' := fun n a ↦ congrArg FieldCopy.ofVal (SubNegMonoid.zsmul_succ' n a.1)
      zsmul_neg' := fun n a ↦ congrArg FieldCopy.ofVal (SubNegMonoid.zsmul_neg' n a.1)
      neg_add_cancel := fun a ↦ congrArg FieldCopy.ofVal (neg_add_cancel a.1)
      add_comm := fun a b ↦ congrArg FieldCopy.ofVal (add_comm a.1 b.1)
      mul := fun a b ↦ ⟨a.1 * b.1⟩
      left_distrib := fun a b c ↦ congrArg FieldCopy.ofVal (left_distrib a.1 b.1 c.1)
      right_distrib := fun a b c ↦ congrArg FieldCopy.ofVal (right_distrib a.1 b.1 c.1)
      zero_mul := fun a ↦ congrArg FieldCopy.ofVal (zero_mul a.1)
      mul_zero := fun a ↦ congrArg FieldCopy.ofVal (mul_zero a.1)
      mul_assoc := fun a b c ↦ congrArg FieldCopy.ofVal (mul_assoc a.1 b.1 c.1)
      one := ⟨1⟩
      one_mul := fun a ↦ congrArg FieldCopy.ofVal (one_mul a.1)
      mul_one := fun a ↦ congrArg FieldCopy.ofVal (mul_one a.1)
      natCast := fun n ↦ ⟨n⟩
      natCast_zero := congrArg FieldCopy.ofVal Nat.cast_zero
      natCast_succ := fun n ↦ congrArg FieldCopy.ofVal (Nat.cast_succ n)
      intCast := fun z ↦ ⟨z⟩
      intCast_ofNat := fun n ↦ congrArg FieldCopy.ofVal (Int.cast_natCast n)
      intCast_negSucc := fun n ↦ congrArg FieldCopy.ofVal (Ring.intCast_negSucc n)
      npow := fun n a ↦ ⟨a.1 ^ n⟩
      npow_zero := fun a ↦ congrArg FieldCopy.ofVal (pow_zero a.1)
      npow_succ := fun n a ↦ congrArg FieldCopy.ofVal (pow_succ a.1 n)
      mul_comm := fun a b ↦ congrArg FieldCopy.ofVal (hcomm a.1 b.1)
      inv := fun a ↦ ⟨@Inv.inv E instF.toInv a.1⟩
      exists_pair_ne := ⟨⟨0⟩, ⟨1⟩, fun h ↦ zero_ne_one (congrArg FieldCopy.val h)⟩
      mul_inv_cancel := fun a ha ↦ congrArg FieldCopy.ofVal <|
        @Field.mul_inv_cancel E instF a.1 fun h0 ↦ ha (congrArg FieldCopy.ofVal h0)
      inv_zero := congrArg FieldCopy.ofVal (@Field.inv_zero E instF)
      nnqsmul := _
      qsmul := _ }

private theorem field_involutive_dichotomy {K : Type*} [Field K] [CharZero K] (σ : K →+* K)
    (hσ : ∀ x, σ (σ x) = x) (K₀ : Subfield K) (hK₀ : ∀ x : K, x ∈ K₀ ↔ σ x = x) :
    K₀ = ⊤ ∨ Module.finrank K₀ K = 2 := by
  by_cases htop : K₀ = ⊤
  · exact Or.inl htop
  · right
    have hex : ∃ a : K, σ a ≠ a := by
      by_contra hall
      push Not at hall
      exact htop (top_unique fun x _ ↦ (hK₀ x).mpr (hall x))
    obtain ⟨a, ha⟩ := hex
    let α : K := a - σ a
    have hα_ne : α ≠ 0 := sub_ne_zero.mpr ha.symm
    have hσα : σ α = -α := by
      simp only [α, map_sub, hσ a]
      abel
    have htwo : (2 : K) ≠ 0 := two_ne_zero
    let e : (K₀ × K₀) ≃ₗ[K₀] K :=
      { toFun := fun p ↦ (p.1 : K) + (p.2 : K) * α
        invFun := fun x ↦
          (⟨(x + σ x) / 2, (hK₀ _).mpr <| by
             rw [map_div₀, map_add, map_ofNat, hσ x, add_comm]⟩,
           ⟨(x - σ x) / (2 * α), (hK₀ _).mpr <| by
             rw [map_div₀, map_sub, map_mul, map_ofNat, hσ x, hσα]
             have hnum : σ x - x = -(x - σ x) := by ring
             have hden : 2 * -α = -(2 * α) := by ring
             rw [hnum, hden, neg_div_neg_eq]⟩)
        map_add' := fun p q ↦ by
          change ((p.1 : K) + (q.1 : K)) + ((p.2 : K) + (q.2 : K)) * α =
            ((p.1 : K) + (p.2 : K) * α) + ((q.1 : K) + (q.2 : K) * α)
          ring
        map_smul' := fun c p ↦ by
          change (c * p.1 : K₀) + (c * p.2 : K₀) * α =
            (c : K) * ((p.1 : K) + (p.2 : K) * α)
          push_cast
          ring
        left_inv := fun ⟨b, c⟩ ↦ by
          have hb : σ (b : K) = (b : K) := (hK₀ b.1).mp b.2
          have hc : σ (c : K) = (c : K) := (hK₀ c.1).mp c.2
          ext
          · change (((b : K) + (c : K) * α) + σ ((b : K) + (c : K) * α)) / 2 = (b : K)
            rw [map_add, map_mul, hb, hc, hσα]
            field_simp [htwo]
            ring
          · change (((b : K) + (c : K) * α) - σ ((b : K) + (c : K) * α)) / (2 * α) = (c : K)
            rw [map_add, map_mul, hb, hc, hσα]
            field_simp [htwo, hα_ne]
            ring
        right_inv := fun x ↦ by
          change (x + σ x) / 2 + ((x - σ x) / (2 * α)) * α = x
          field_simp [htwo, hα_ne]
          ring }
    rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self]

private theorem existsUnique_scalar_end_of_finrank_eq_one {W : Type*} [AddCommGroup W]
    [Module ℂ W] (hdim : Module.finrank ℂ W = 1) (T : Module.End ℂ W) :
    ∃! c : ℂ, ∀ v : W, T v = c • v := by
  have : Nontrivial W := Module.nontrivial_of_finrank_eq_succ hdim
  obtain ⟨e, he0⟩ := exists_ne (0 : W)
  have hspan : ∀ v : W, ∃ c : ℂ, c • e = v :=
    (finrank_eq_one_iff_of_ne_zero' e he0).mp hdim
  obtain ⟨c, hc⟩ := hspan (T e)
  refine ⟨c, fun v ↦ ?_, fun c' hc' ↦ ?_⟩
  · obtain ⟨d, rfl⟩ := hspan v
    rw [map_smul, ← hc, smul_smul, mul_comm, ← smul_smul]
  · have hsub : (c' - c) • e = 0 := by rw [sub_smul, ← hc' e, hc, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right he0)

namespace IsAmpleHodgePairing

variable {Vℤ : Type u} {Vℚ : Type v} {Vℂ : Type w}
variable [AddCommGroup Vℤ] [AddCommGroup Vℚ] [Module ℚ Vℚ] [AddCommGroup Vℂ] [Module ℂ Vℂ]
variable {ιℚ : Vℤ →ₗ[ℤ] Vℚ} {ιℂ : Vℤ →ₗ[ℤ] Vℂ}
variable {hℚ : IsBaseChange ℚ ιℚ} {hℂ : IsBaseChange ℂ ιℂ}
variable {n : ℤ} {hs : HodgeStructure hℂ n} [FiniteDimensional ℚ Vℚ]
variable {Q : LinearMap.BilinForm ℚ Vℚ} {ℓ : Vℚ}

/-- **The rational Hodge endomorphism algebra of the transcendental Hodge substructure** `T(H)`. -/
noncomputable abbrev transcendentalEndSubalgebra {p : ℤ} {hn : n = 2 * p}
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) :
    Subalgebra ℚ (Module.End ℚ hA.transcendentalSubstructure.WQ) :=
  ratHodgeEndSubalgebra
    (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
    (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
    hA.transcendentalSubstructure.hodgeStructure

section K3Type

variable {hn : n = 2 * (1 : ℤ)}

/-- **Zarhin's theorem (part 1a): nontriviality of the transcendental substructure.** For an
effective weight-`2` pure Hodge structure with `h^{2, 0}(H) = 1` and an ample Hodge pairing,
`T(H) ≠ ⊥`. -/
theorem transcendentalSubstructure_ne_bot_of_hodgeNumber_two_eq_one
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hh20 : hs.hodgeNumber 2 = 1) :
    hA.transcendentalSubstructure ≠ ⊥ := by
  intro hbot
  have hWC : hA.transcendentalSubstructure.WC = ⊥ := by
    rw [hbot, RationalHodgeSubstructure.bot_WC]
  have hpiece : hs.piece 2 = ⊥ := by
    have h := hA.transcendentalSubstructure_WC_inf_piece_of_ne (q := 2) (by decide)
    rwa [hWC, bot_inf_eq, eq_comm] at h
  rw [hs.hodgeNumber_def, hpiece, finrank_bot] at hh20
  exact zero_ne_one hh20

private theorem eq_bot_of_le_transcendentalSubstructure_of_hodgeNumber_two_eq_zero
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (heff : hs.IsEffective)
    {W : RationalHodgeSubstructure hℚ hs} (hWT : W ≤ hA.transcendentalSubstructure)
    (hW2 : W.hodgeStructure.hodgeNumber 2 = 0) :
    W = ⊥ := by
  have : FiniteDimensional ℂ Vℂ :=
    Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
  have : FiniteDimensional ℂ (rationalToComplexSubmodule hℚ hℂ W.WQ) :=
    Submodule.finiteDimensional_of_le le_top
  have hWpiece2 : W.WC ⊓ hs.piece 2 = ⊥ := by
    have hbot := (W.hodgeStructure.hodgeNumber_eq_zero_iff 2).mp hW2
    rw [W.hodgeStructure_piece] at hbot
    refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxW, hx2⟩ ↦ ?_
    have hmem : (⟨x, W.WC_def ▸ hxW⟩ : rationalToComplexSubmodule hℚ hℂ W.WQ) ∈
        (hs.piece 2).comap (rationalToComplexSubmodule hℚ hℂ W.WQ).subtype := hx2
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hW0 : W.hodgeStructure.hodgeNumber 0 = 0 := by
    have hsymm := W.hodgeStructure.hodgeNumber_symm 2
    have hidx : n - 2 = 0 := by omega
    rwa [hidx, eq_comm, hW2] at hsymm
  have hWpiece0 : W.WC ⊓ hs.piece 0 = ⊥ := by
    have hbot := (W.hodgeStructure.hodgeNumber_eq_zero_iff 0).mp hW0
    rw [W.hodgeStructure_piece] at hbot
    refine (Submodule.eq_bot_iff _).mpr fun x ⟨hxW, hx0⟩ ↦ ?_
    have hmem : (⟨x, W.WC_def ▸ hxW⟩ : rationalToComplexSubmodule hℚ hℂ W.WQ) ∈
        (hs.piece 0).comap (rationalToComplexSubmodule hℚ hℂ W.WQ).subtype := hx0
    rw [hbot, Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  have hWle1 : W.WC ≤ hs.piece 1 := by
    rw [W.WC_eq_iSup_inf_piece]
    refine iSup_le fun q ↦ ?_
    by_cases hq_bot : hs.piece q = ⊥
    · rw [hq_bot, inf_bot_eq]; exact bot_le
    · have hq_bounds := (hs.isEffective_iff_piece_ne_bot.mp heff) q hq_bot
      have hcases : q = 0 ∨ q = 1 ∨ q = 2 := by
        rcases hq_bounds with ⟨hq0, hqn⟩
        omega
      rcases hcases with rfl | rfl | rfl
      · rw [hWpiece0]; exact bot_le
      · exact inf_le_right
      · rw [hWpiece2]; exact bot_le
  have hWalg : W ≤ algebraicSubstructure hℚ hℂ hs 1 :=
    (WC_le_piece_iff_le_algebraicSubstructure W).mp hWle1
  have hinf_bot := hA.isCompl_algebraicSubstructure_transcendentalSubstructure.inf_eq_bot
  exact eq_bot_iff.mpr (hinf_bot ▸ le_inf hWalg hWT)

private noncomputable def liftSubstructure (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (U : RationalHodgeSubstructure
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      hA.transcendentalSubstructure.hodgeStructure) :
    RationalHodgeSubstructure hℚ hs :=
  RationalHodgeSubstructure.ofRationalMorphismRange (f := hA.transcendentalSubstructure.WQ.subtype
      ∘ₗ U.WQ.subtype) <| by
    rw [rationalMapToComplex_comp
      (isBaseChange_integralSubmoduleToRational
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ) U.WQ)
      (isBaseChange_integralSubmoduleToComplex
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ) U.WQ)
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
      hℚ hℂ,
      rationalMapToComplex_subtype, rationalMapToComplex_subtype]
    exact hA.transcendentalSubstructure.isMorphism_subtype.comp U.isMorphism_subtype

/-- **Zarhin's theorem (part 1b): simplicity of `⊤` in the substructure lattice of `T(H)`.**
Under effectivity of `hs` and `h^{2, 0}(H) = 1` in weight `2`, `⊤` is an atom of
`RationalHodgeSubstructure _ hA.transcendentalSubstructure.hodgeStructure`. -/
theorem isAtom_top_transcendentalSubstructure (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    IsAtom (⊤ : RationalHodgeSubstructure
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      hA.transcendentalSubstructure.hodgeStructure) := by
  have : FiniteDimensional ℂ (rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ) :=
    Module.Finite.equiv (rationalToComplexLinearEquiv
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ))
  have hT20 : hA.transcendentalSubstructure.hodgeStructure.hodgeNumber 2 = 1 := by
    rw [hA.transcendentalSubstructure_hodgeNumber_of_ne (by decide), hh20]
  refine ⟨fun htop_bot ↦ ?_, fun U hU_lt ↦ ?_⟩
  · have hWQ : (⊤ : Submodule ℚ hA.transcendentalSubstructure.WQ) = ⊥ := by
      have h1 := congrArg RationalHodgeSubstructure.WQ htop_bot
      simpa using h1
    apply hA.transcendentalSubstructure_ne_bot_of_hodgeNumber_two_eq_one hh20
    apply RationalHodgeSubstructure.ext
    rw [RationalHodgeSubstructure.bot_WQ, Submodule.eq_bot_iff]
    intro x hx
    have hmem : (⟨x, hx⟩ : hA.transcendentalSubstructure.WQ) ∈
        (⊥ : Submodule ℚ hA.transcendentalSubstructure.WQ) := by
      rw [← hWQ]; exact Submodule.mem_top
    rw [Submodule.mem_bot] at hmem
    exact congrArg Subtype.val hmem
  · let U' := RationalHodgeSubstructure.ratOrthogonal hA.transcendentalPolarization U
    have hcompl_WC := RationalHodgeSubstructure.isCompl_WC_ratOrthogonal_WC
      hA.transcendentalPolarization U
    have hsup := U.isSubstructure.piece_eq_sup U'.isSubstructure hcompl_WC 2
    have hdisj : Disjoint (U.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2)
        (U'.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2) :=
      hcompl_WC.disjoint.mono inf_le_left inf_le_left
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq
      (U.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2)
      (U'.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2)
    rw [← hsup, hdisj.eq_bot, finrank_bot, add_zero,
      ← hA.transcendentalSubstructure.hodgeStructure.hodgeNumber_def, hT20] at hdim
    have hzero_bot : ∀ V : RationalHodgeSubstructure
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        hA.transcendentalSubstructure.hodgeStructure,
        Module.finrank ℂ ↥(V.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2) = 0 →
        V = ⊥ := by
      intro V hV0
      have hV_piece2_bot : V.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2 = ⊥ :=
        Submodule.finrank_eq_zero.mp hV0
      let W := hA.liftSubstructure V
      have hWQ_eq : W.WQ =
          LinearMap.range (hA.transcendentalSubstructure.WQ.subtype ∘ₗ V.WQ.subtype) := by
        dsimp [W, liftSubstructure]
        exact RationalHodgeSubstructure.ofRationalMorphismRange_WQ _
      have hWT : W ≤ hA.transcendentalSubstructure := by
        rw [RationalHodgeSubstructure.le_def, hWQ_eq]
        rintro _ ⟨x, rfl⟩
        exact (V.WQ.subtype x).2
      have hWC_eq : W.WC = V.WC.map
          (rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ).subtype := by
        dsimp [W, liftSubstructure]
        rw [RationalHodgeSubstructure.ofRationalMorphismRange_WC,
          rationalMapToComplex_comp
            (isBaseChange_integralSubmoduleToRational
              (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ) V.WQ)
            (isBaseChange_integralSubmoduleToComplex
              (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
              (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ) V.WQ)
            (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
            (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
            hℚ hℂ,
          rationalMapToComplex_subtype, rationalMapToComplex_subtype,
          LinearMap.range_comp, Submodule.range_subtype, V.WC_def]
      have hW2 : W.hodgeStructure.hodgeNumber 2 = 0 := by
        have : FiniteDimensional ℂ Vℂ :=
          Module.Finite.equiv (rationalToComplexLinearEquiv hℚ hℂ)
        have : FiniteDimensional ℂ (rationalToComplexSubmodule hℚ hℂ W.WQ) :=
          Submodule.finiteDimensional_of_le le_top
        rw [W.hodgeStructure.hodgeNumber_eq_zero_iff, W.hodgeStructure_piece]
        refine (Submodule.eq_bot_iff _).mpr fun y hy ↦ Subtype.ext ?_
        have hyW : (y : Vℂ) ∈ W.WC := W.WC_def.symm ▸ y.2
        rw [hWC_eq] at hyW
        obtain ⟨z, hzV, hzy⟩ := hyW
        have hz2 : z ∈ hA.transcendentalSubstructure.hodgeStructure.piece 2 := by
          rw [hA.transcendentalSubstructure.hodgeStructure_piece, Submodule.mem_comap]
          simpa [hzy] using hy
        have hz_inf : z ∈ V.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2 :=
          ⟨hzV, hz2⟩
        rw [hV_piece2_bot, Submodule.mem_bot] at hz_inf
        rw [← hzy, hz_inf, map_zero, Submodule.coe_zero]
      have hW_bot :=
        hA.eq_bot_of_le_transcendentalSubstructure_of_hodgeNumber_two_eq_zero heff hWT hW2
      apply RationalHodgeSubstructure.ext
      rw [RationalHodgeSubstructure.bot_WQ, Submodule.eq_bot_iff]
      intro x hx
      have hmemW : (x : Vℚ) ∈ W.WQ := by
        rw [hWQ_eq]
        exact ⟨⟨x, hx⟩, rfl⟩
      rw [hW_bot, RationalHodgeSubstructure.bot_WQ, Submodule.mem_bot] at hmemW
      exact Subtype.ext hmemW
    rcases Nat.eq_zero_or_pos
        (Module.finrank ℂ ↥(U.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2)) with
      hU0 | hUpos
    · exact hzero_bot U hU0
    · have hU'0 :
          Module.finrank ℂ ↥(U'.WC ⊓ hA.transcendentalSubstructure.hodgeStructure.piece 2) = 0 :=
        by omega
      have hU'_bot : U' = ⊥ := hzero_bot U' hU'0
      have hcompl := RationalHodgeSubstructure.isCompl_ratOrthogonal hA.transcendentalPolarization U
      change IsCompl U U' at hcompl
      have hU_top : U = ⊤ := by
        have hsup_top := hcompl.sup_eq_top
        rwa [hU'_bot, sup_bot_eq] at hsup_top
      exact absurd hU_top hU_lt.ne

/-- **Zarhin's theorem (part 1c): simplicity of `T(H)` in the ambient substructure lattice.**
Under effectivity of `hs` and `h^{2, 0}(H) = 1` in weight `2`, `T(H)` is an atom of
`RationalHodgeSubstructure hℚ hs`. -/
theorem isAtom_transcendentalSubstructure (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    IsAtom hA.transcendentalSubstructure := by
  have hatom_top := hA.isAtom_top_transcendentalSubstructure heff hh20
  refine ⟨hA.transcendentalSubstructure_ne_bot_of_hodgeNumber_two_eq_one hh20, fun W hWT ↦ ?_⟩
  let f : hA.transcendentalSubstructure.WQ →ₗ[ℚ] Vℚ := hA.transcendentalSubstructure.WQ.subtype
  let U_WQ : Submodule ℚ hA.transcendentalSubstructure.WQ := W.WQ.comap f
  have hU_sub : hA.transcendentalSubstructure.hodgeStructure.IsSubstructure
      (rationalToComplexSubmodule
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        U_WQ) := by
    rw [rationalToComplexSubmodule_comap_subtype]
    refine hA.transcendentalSubstructure.hodgeStructure.isSubstructure_of_proj_mem
      (fun x hx ↦ ?_) (fun q x hx ↦ ?_)
    · rw [Submodule.mem_comap] at hx ⊢
      rw [latticeConjugation_toEquiv_apply, Submodule.coe_subtype,
        coe_latticeConj_integralSubmoduleToComplex, ← latticeConjugation_toEquiv_apply]
      exact W.WC_def ▸ W.isSubstructure.conj_mem x.1 (W.WC_def.symm ▸ hx)
    · rw [Submodule.mem_comap] at hx ⊢
      have hproj := hA.transcendentalSubstructure.isMorphism_subtype.proj_apply q x
      rw [Submodule.coe_subtype] at hproj
      rw [Submodule.coe_subtype, ← hproj]
      exact W.WC_def ▸ W.isSubstructure.proj_mem (W.WC_def.symm ▸ hx) q
  let U : RationalHodgeSubstructure
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      hA.transcendentalSubstructure.hodgeStructure :=
    RationalHodgeSubstructure.ofIsSubstructure U_WQ hU_sub
  have hU_WQ : U.WQ = U_WQ := RationalHodgeSubstructure.ofIsSubstructure_WQ U_WQ hU_sub
  have hU_ne_top : U ≠ ⊤ := by
    intro hU_top
    apply hWT.ne
    apply RationalHodgeSubstructure.ext
    refine le_antisymm hWT.le fun x hxT ↦ ?_
    have hmem : (⟨x, hxT⟩ : hA.transcendentalSubstructure.WQ) ∈ U.WQ := by
      rw [hU_top, RationalHodgeSubstructure.top_WQ]
      exact Submodule.mem_top
    rwa [hU_WQ, Submodule.mem_comap] at hmem
  have hU_bot : U = ⊥ := (hatom_top.le_iff.mp le_top).resolve_right hU_ne_top
  apply RationalHodgeSubstructure.ext
  rw [RationalHodgeSubstructure.bot_WQ, Submodule.eq_bot_iff]
  intro x hxW
  have hxT : x ∈ hA.transcendentalSubstructure.WQ := hWT.le hxW
  have hmemU : (⟨x, hxT⟩ : hA.transcendentalSubstructure.WQ) ∈ U.WQ := by
    rw [hU_WQ, Submodule.mem_comap]
    exact hxW
  rw [hU_bot, RationalHodgeSubstructure.bot_WQ, Submodule.mem_bot] at hmemU
  exact congrArg Subtype.val hmemU

private noncomputable def zarhinEigenvalueFun (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (hh20 : hs.hodgeNumber 2 = 1) (f : hA.transcendentalEndSubalgebra) : ℂ :=
  (existsUnique_scalar_end_of_finrank_eq_one
    (by
      rw [← HodgeStructureOn.hodgeNumber_def,
        hA.transcendentalSubstructure_hodgeNumber_of_ne (by decide), hh20])
    ((isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2)).choose

private theorem zarhinEigenvalueFun_spec (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (hh20 : hs.hodgeNumber 2 = 1) (f : hA.transcendentalEndSubalgebra)
    (v : hA.transcendentalSubstructure.hodgeStructure.piece 2) :
    (isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2 v =
      hA.zarhinEigenvalueFun hh20 f • v :=
  (existsUnique_scalar_end_of_finrank_eq_one
    (by
      rw [← HodgeStructureOn.hodgeNumber_def,
        hA.transcendentalSubstructure_hodgeNumber_of_ne (by decide), hh20])
    ((isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2)).choose_spec.1 v

private theorem eq_zarhinEigenvalueFun (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (hh20 : hs.hodgeNumber 2 = 1) (f : hA.transcendentalEndSubalgebra) {c : ℂ}
    (hc : ∀ v : hA.transcendentalSubstructure.hodgeStructure.piece 2,
      (isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2 v = c • v) :
    c = hA.zarhinEigenvalueFun hh20 f :=
  (existsUnique_scalar_end_of_finrank_eq_one
    (by
      rw [← HodgeStructureOn.hodgeNumber_def,
        hA.transcendentalSubstructure_hodgeNumber_of_ne (by decide), hh20])
    ((isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2)).unique hc
    (hA.zarhinEigenvalueFun_spec hh20 f)

/-- **Zarhin's theorem (part 2): the holomorphic `(2, 0)`-eigenvalue `ℚ`-algebra homomorphism**
`λ : End_Hodge(T(H)) →ₐ[ℚ] ℂ` acting by scalar multiplication on `T(H)ℂ ∩ H^{2, 0} = H^{2, 0}`
when `h^{2, 0}(H) = 1`. -/
noncomputable def zarhinEigenvalue (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (hh20 : hs.hodgeNumber 2 = 1) :
    hA.transcendentalEndSubalgebra →ₐ[ℚ] ℂ where
  toFun := hA.zarhinEigenvalueFun hh20
  map_one' := by
    symm
    refine hA.eq_zarhinEigenvalueFun hh20 1 fun v ↦ ?_
    ext
    simp [Module.End.one_eq_id]
  map_mul' f g := by
    symm
    refine hA.eq_zarhinEigenvalueFun hh20 (f * g) fun v ↦ ?_
    have hcomp : (isMorphism_of_mem_ratHodgeEndSubalgebra (f * g).2).pieceMap 2 v =
        (isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2
          ((isMorphism_of_mem_ratHodgeEndSubalgebra g.2).pieceMap 2 v) := by
      ext
      simp only [HodgeStructureOn.IsMorphism.coe_pieceMap_apply, MulMemClass.coe_mul,
        Module.End.mul_eq_comp]
      rw [rationalMapToComplex_comp
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        g.1 f.1, LinearMap.comp_apply]
    rw [hcomp, hA.zarhinEigenvalueFun_spec hh20 g v, map_smul,
      hA.zarhinEigenvalueFun_spec hh20 f v, smul_smul, mul_comm]
  map_zero' := by
    symm
    refine hA.eq_zarhinEigenvalueFun hh20 0 fun v ↦ ?_
    ext
    simp
  map_add' f g := by
    symm
    refine hA.eq_zarhinEigenvalueFun hh20 (f + g) fun v ↦ ?_
    have hadd : (isMorphism_of_mem_ratHodgeEndSubalgebra (f + g).2).pieceMap 2 v =
        (isMorphism_of_mem_ratHodgeEndSubalgebra f.2).pieceMap 2 v +
          (isMorphism_of_mem_ratHodgeEndSubalgebra g.2).pieceMap 2 v := by
      ext
      simp only [HodgeStructureOn.IsMorphism.coe_pieceMap_apply,
        AddMemClass.coe_add, rationalMapToComplex_add, LinearMap.add_apply]
    rw [hadd, hA.zarhinEigenvalueFun_spec hh20 f v, hA.zarhinEigenvalueFun_spec hh20 g v, add_smul]
  commutes' q := by
    symm
    refine hA.eq_zarhinEigenvalueFun hh20 (algebraMap ℚ hA.transcendentalEndSubalgebra q) fun v ↦ ?_
    ext
    simp only [HodgeStructureOn.IsMorphism.coe_pieceMap_apply, Submodule.coe_smul_of_tower]
    have hq : (algebraMap ℚ hA.transcendentalEndSubalgebra q :
        Module.End ℚ hA.transcendentalSubstructure.WQ) = q • LinearMap.id := by
      ext; rfl
    rw [hq, rationalMapToComplex_smul, rationalMapToComplex_id]
    rfl

/-- Defining scalar-action property of `zarhinEigenvalue` on `T(H).hodgeStructure.piece 2`. -/
theorem rationalMapToComplex_eq_zarhinEigenvalue_smul
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hh20 : hs.hodgeNumber 2 = 1)
    (f : hA.transcendentalEndSubalgebra)
    {η : rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ}
    (hη : η ∈ hA.transcendentalSubstructure.hodgeStructure.piece 2) :
    rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        f.1 η = hA.zarhinEigenvalue hh20 f • η := by
  have hspec := congrArg Subtype.val (hA.zarhinEigenvalueFun_spec hh20 f ⟨η, hη⟩)
  change _ = hA.zarhinEigenvalueFun hh20 f • η
  simpa only [HodgeStructureOn.IsMorphism.coe_pieceMap_apply, SetLike.val_smul] using hspec

/-- Ambient `H^{2, 0}` formulation of `zarhinEigenvalue`: for every `ω ∈ hs.piece 2`, lifting `ω`
into `T(H)ℂ` via `piece_le_transcendentalSubstructure_WC` and applying `fℂ` scales `ω` by
`hA.zarhinEigenvalue hh20 f`. -/
theorem coe_rationalMapToComplex_eq_zarhinEigenvalue_smul
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hh20 : hs.hodgeNumber 2 = 1)
    (f : hA.transcendentalEndSubalgebra) {ω : Vℂ} (hω : ω ∈ hs.piece 2) :
    let ωT : rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ :=
      ⟨ω, hA.transcendentalSubstructure.WC_def ▸
        hA.piece_le_transcendentalSubstructure_WC (by decide) hω⟩
    (rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        f.1 ωT : Vℂ) = hA.zarhinEigenvalue hh20 f • ω := by
  intro ωT
  have hωT : ωT ∈ hA.transcendentalSubstructure.hodgeStructure.piece 2 := by
    rw [hA.transcendentalSubstructure.hodgeStructure_piece]
    exact hω
  exact congrArg Subtype.val (hA.rationalMapToComplex_eq_zarhinEigenvalue_smul hh20 f hωT)

/-- Uniqueness of `zarhinEigenvalue f`: any scalar `c : ℂ` acting as `fℂ` on all
`η ∈ T(H).hodgeStructure.piece 2` equals `hA.zarhinEigenvalue hh20 f`. -/
theorem eq_zarhinEigenvalue_of_forall_piece_two
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ) (hh20 : hs.hodgeNumber 2 = 1)
    (f : hA.transcendentalEndSubalgebra) {c : ℂ}
    (hc : ∀ η ∈ hA.transcendentalSubstructure.hodgeStructure.piece 2,
      rationalMapToComplex
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
        (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
        f.1 η = c • η) :
    c = hA.zarhinEigenvalue hh20 f := by
  refine hA.eq_zarhinEigenvalueFun hh20 f fun v ↦ Subtype.ext ?_
  simpa only [HodgeStructureOn.IsMorphism.coe_pieceMap_apply, SetLike.val_smul] using
    hc v.1 v.2

/-- **Zarhin's theorem (part 2b): injectivity of the `(2, 0)`-eigenvalue map.** Under effectivity
of `hs` and `h^{2, 0}(H) = 1`, `zarhinEigenvalue : End_Hodge(T(H)) →ₐ[ℚ] ℂ` is injective. -/
theorem zarhinEigenvalue_injective (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    Function.Injective (hA.zarhinEigenvalue hh20) := by
  intro f g hfg
  suffices hzero : f - g = 0 from sub_eq_zero.mp hzero
  have hf : hA.zarhinEigenvalue hh20 (f - g) = 0 := by
    rw [map_sub, hfg, sub_self]
  by_contra hne
  have hbij := bijective_of_mem_ratHodgeEndSubalgebra_of_isAtom
    (hA.isAtom_top_transcendentalSubstructure heff hh20) (f - g).2 (Subtype.coe_ne_coe.mpr hne)
  have hfℂ_inj : Function.Injective (rationalMapToComplex
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToRational hℚ hA.transcendentalSubstructure.WQ)
      (isBaseChange_integralSubmoduleToComplex hℚ hℂ hA.transcendentalSubstructure.WQ)
      (f - g).1) := by
    rw [← LinearMap.ker_eq_bot, ker_rationalMapToComplex, rationalToComplexSubmodule_eq_bot_iff,
      LinearMap.ker_eq_bot]
    exact hbij.1
  have hT20 : Module.finrank ℂ (hA.transcendentalSubstructure.hodgeStructure.piece 2) = 1 := by
    rw [← HodgeStructureOn.hodgeNumber_def,
      hA.transcendentalSubstructure_hodgeNumber_of_ne (by decide), hh20]
  have : Nontrivial (hA.transcendentalSubstructure.hodgeStructure.piece 2) :=
    Module.nontrivial_of_finrank_eq_succ hT20
  obtain ⟨η, hη0⟩ := exists_ne (0 : hA.transcendentalSubstructure.hodgeStructure.piece 2)
  have hη_eq := hA.rationalMapToComplex_eq_zarhinEigenvalue_smul hh20 (f - g) η.2
  rw [hf, zero_smul] at hη_eq
  exact hη0 (Subtype.ext (hfℂ_inj (hη_eq.trans (map_zero _).symm)))

/-- **Zarhin's theorem (part 3a): commutativity of `End_Hodge(T(H))`.** -/
theorem mul_comm_transcendentalEndSubalgebra (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1)
    (a b : hA.transcendentalEndSubalgebra) :
    a * b = b * a :=
  hA.zarhinEigenvalue_injective heff hh20 <| by
    rw [map_mul, map_mul, mul_comm]

/-- **Zarhin's theorem (part 3b): commutative field structure on `E = End_Hodge(T(H))`**, extending
the `Subalgebra ℚ (Module.End ℚ T(H))` ring structure. -/
@[implicit_reducible]
noncomputable def zarhinField (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    Field hA.transcendentalEndSubalgebra := by
  classical
  have hatom := hA.isAtom_top_transcendentalSubstructure heff hh20
  have : Nontrivial hA.transcendentalSubstructure.WQ := nontrivial_of_isAtom_top hatom
  have : Nontrivial hA.transcendentalEndSubalgebra :=
    ⟨⟨0, 1, fun h01 ↦
      one_ne_zero (α := Module.End ℚ hA.transcendentalSubstructure.WQ)
        (congrArg Subtype.val h01).symm⟩⟩
  let instCR : CommRing hA.transcendentalEndSubalgebra :=
    { (inferInstance : Ring hA.transcendentalEndSubalgebra) with
      mul_comm := hA.mul_comm_transcendentalEndSubalgebra heff hh20 }
  exact @Field.ofIsUnitOrEqZero hA.transcendentalEndSubalgebra _ instCR fun x ↦
    if hx : x = 0 then Or.inr hx else Or.inl (isUnit_of_ne_zero_of_isAtom hatom hx)

/-- **Zarhin's theorem (part 3c): `[E : ℚ]` divides `dim_ℚ T(H)`.** -/
theorem finrank_transcendentalEndSubalgebra_dvd_finrank
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    Module.finrank ℚ hA.transcendentalEndSubalgebra ∣
      Module.finrank ℚ hA.transcendentalSubstructure.WQ := by
  have hatom := hA.isAtom_top_transcendentalSubstructure heff hh20
  have : Nontrivial hA.transcendentalSubstructure.WQ := nontrivial_of_isAtom_top hatom
  have : Nontrivial hA.transcendentalEndSubalgebra :=
    ⟨⟨0, 1, fun h01 ↦
      one_ne_zero (α := Module.End ℚ hA.transcendentalSubstructure.WQ)
        (congrArg Subtype.val h01).symm⟩⟩
  let E := hA.transcendentalEndSubalgebra
  let V := hA.transcendentalSubstructure.WQ
  let _ : Field (FieldCopy E) :=
    fieldCopyField (hA.mul_comm_transcendentalEndSubalgebra heff hh20)
      fun x hx ↦ isUnit_of_ne_zero_of_isAtom hatom hx
  let _ : Algebra ℚ (FieldCopy E) := RingHom.toAlgebra
    { toFun := fun q ↦ ⟨algebraMap ℚ E q⟩
      map_one' := congrArg FieldCopy.ofVal (map_one (algebraMap ℚ E))
      map_mul' := fun x y ↦ congrArg FieldCopy.ofVal (map_mul (algebraMap ℚ E) x y)
      map_zero' := congrArg FieldCopy.ofVal (map_zero (algebraMap ℚ E))
      map_add' := fun x y ↦ congrArg FieldCopy.ofVal (map_add (algebraMap ℚ E) x y) }
  let φ : FieldCopy E →+* Module.End ℚ V :=
    { toFun := fun a ↦ a.1.1
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  let _ : Module (FieldCopy E) V := Module.compHom V φ
  have : IsScalarTower ℚ (FieldCopy E) V :=
    { smul_assoc := fun q a v ↦ by
        change ((algebraMap ℚ E q * a.1).1) v = q • (a.1.1 v)
        rw [← Algebra.smul_def]
        rfl }
  let linEqv : FieldCopy E ≃ₗ[ℚ] E :=
    { toFun := FieldCopy.val
      invFun := FieldCopy.ofVal
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun q a ↦ Algebra.smul_def q a.1 }
  change Module.finrank ℚ E ∣ Module.finrank ℚ V
  rw [← linEqv.finrank_eq]
  exact ⟨Module.finrank (FieldCopy E) V, (Module.finrank_mul_finrank ℚ (FieldCopy E) V).symm⟩

/-- **Zarhin's theorem (part 3d): complex conjugation compatibility of the Rosati involution.**
For every `f ∈ E = End_Hodge(T(H))`, `λ(f†) = conj(λ(f))`. -/
theorem zarhinEigenvalue_rosatiInvolution (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (hh20 : hs.hodgeNumber 2 = 1) (f : hA.transcendentalEndSubalgebra) :
    hA.zarhinEigenvalue hh20 (hA.transcendentalPolarization.rosatiInvolution f) =
      starRingEnd ℂ (hA.zarhinEigenvalue hh20 f) := by
  let P_T := hA.transcendentalPolarization
  have hT20 : Module.finrank ℂ (hA.transcendentalSubstructure.hodgeStructure.piece 2) = 1 := by
    rw [← HodgeStructureOn.hodgeNumber_def,
      hA.transcendentalSubstructure_hodgeNumber_of_ne (by decide), hh20]
  have : Nontrivial (hA.transcendentalSubstructure.hodgeStructure.piece 2) :=
    Module.nontrivial_of_finrank_eq_succ hT20
  obtain ⟨η, hη0⟩ := exists_ne (0 : hA.transcendentalSubstructure.hodgeStructure.piece 2)
  have hη_ne : (η : rationalToComplexSubmodule hℚ hℂ hA.transcendentalSubstructure.WQ) ≠ 0 :=
    Subtype.coe_ne_coe.mpr hη0
  have hnorm_ne : P_T.hodgeForm η.1 η.1 ≠ 0 := (P_T.hodgeForm_self_pos hη_ne).ne'
  have hadj := P_T.hodgeForm_rationalMapToComplex_left f.2 η.1 η.1
  rw [← P_T.coe_rosatiInvolution f] at hadj
  rw [hA.rationalMapToComplex_eq_zarhinEigenvalue_smul hh20 f η.2,
    hA.rationalMapToComplex_eq_zarhinEigenvalue_smul hh20 (P_T.rosatiInvolution f) η.2,
    LinearMap.map_smulₛₗ, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hadj
  exact mul_right_cancel₀ hnorm_ne hadj.symm

/-- **The Rosati-fixed subfield** `E₀ = {f ∈ E | f† = f}` of `(E, zarhinField)`. -/
noncomputable def zarhinFixedSubfield (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    @Subfield hA.transcendentalEndSubalgebra (hA.zarhinField heff hh20).toDivisionRing :=
  let τ := hA.transcendentalPolarization.rosatiInvolution
  let instF := hA.zarhinField heff hh20
  have hmul : ∀ x y : hA.transcendentalEndSubalgebra, τ (x * y) = τ x * τ y := fun x y ↦ by
    rw [hA.transcendentalPolarization.rosatiInvolution_mul,
      hA.mul_comm_transcendentalEndSubalgebra heff hh20]
  @Subfield.mk hA.transcendentalEndSubalgebra instF.toDivisionRing
    { toSubsemiring :=
        { toSubmonoid :=
            { carrier := {f : hA.transcendentalEndSubalgebra | τ f = f}
              mul_mem' := fun {a b} ha hb ↦ by
                change τ a = a at ha
                change τ b = b at hb
                change τ (a * b) = a * b
                rw [hmul, ha, hb]
              one_mem' := hA.transcendentalPolarization.rosatiInvolution_one }
          add_mem' := fun {a b} ha hb ↦ by
            change τ a = a at ha
            change τ b = b at hb
            change τ (a + b) = a + b
            rw [map_add, ha, hb]
          zero_mem' := map_zero τ }
      neg_mem' := fun {a} ha ↦ by
        change τ a = a at ha
        change τ (-a) = -a
        rw [map_neg, ha] }
    (fun {a} ha ↦ by
      change τ a = a at ha
      let _ : Field hA.transcendentalEndSubalgebra := instF
      change τ a⁻¹ = a⁻¹
      rcases eq_or_ne a 0 with rfl | ha0
      · rw [inv_zero]
        exact map_zero τ
      · have hτ_prod : a * τ a⁻¹ = 1 := by
          calc a * τ a⁻¹ = τ a * τ a⁻¹ := by rw [ha]
            _ = τ (a * a⁻¹) := (hmul a a⁻¹).symm
            _ = τ 1 := by rw [mul_inv_cancel₀ ha0]
            _ = 1 := hA.transcendentalPolarization.rosatiInvolution_one
        exact mul_left_cancel₀ ha0 (hτ_prod.trans (mul_inv_cancel₀ ha0).symm))

/-- Carrier-set unfolding identity for `zarhinFixedSubfield`. -/
theorem zarhinFixedSubfield_def (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    @SetLike.coe _ _ (@Subfield.instSetLike _ (hA.zarhinField heff hh20).toDivisionRing)
        (hA.zarhinFixedSubfield heff hh20) =
      {f : hA.transcendentalEndSubalgebra |
        hA.transcendentalPolarization.rosatiInvolution f = f} := by
  rfl

/-- Membership criterion for `zarhinFixedSubfield`: `f` belongs to `E₀` iff `f` is fixed by the
Rosati involution. -/
@[simp, grind =]
theorem mem_zarhinFixedSubfield_iff (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1)
    {f : hA.transcendentalEndSubalgebra} :
    @Membership.mem _ _
      (@SetLike.instMembership _ _
        (@Subfield.instSetLike _ (hA.zarhinField heff hh20).toDivisionRing))
      (hA.zarhinFixedSubfield heff hh20) f ↔
      hA.transcendentalPolarization.rosatiInvolution f = f := by
  rfl

/-- An endomorphism `f ∈ E` lies in `E₀` if and only if its `(2, 0)`-eigenvalue has zero imaginary
part (`λ(f) ∈ ℝ`). -/
theorem mem_zarhinFixedSubfield_iff_im_eq_zero (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1)
    {f : hA.transcendentalEndSubalgebra} :
    @Membership.mem _ _
      (@SetLike.instMembership _ _
        (@Subfield.instSetLike _ (hA.zarhinField heff hh20).toDivisionRing))
      (hA.zarhinFixedSubfield heff hh20) f ↔
      (hA.zarhinEigenvalue hh20 f).im = 0 := by
  rw [hA.mem_zarhinFixedSubfield_iff heff hh20, ← Complex.conj_eq_iff_im,
    ← hA.zarhinEigenvalue_rosatiInvolution hh20 f]
  exact ⟨fun h ↦ by rw [h], fun h ↦ hA.zarhinEigenvalue_injective heff hh20 h⟩

/-- Every element of the Rosati-fixed subfield `E₀` has real `(2, 0)`-eigenvalue (`im = 0`). -/
theorem zarhinEigenvalue_im_eq_zero_of_mem_zarhinFixedSubfield
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1)
    {f : hA.transcendentalEndSubalgebra}
    (hf : @Membership.mem _ _
      (@SetLike.instMembership _ _
        (@Subfield.instSetLike _ (hA.zarhinField heff hh20).toDivisionRing))
      (hA.zarhinFixedSubfield heff hh20) f) :
    (hA.zarhinEigenvalue hh20 f).im = 0 :=
  (hA.mem_zarhinFixedSubfield_iff_im_eq_zero heff hh20).mp hf

/-- Every element of `E₀` maps under `zarhinEigenvalue` to a real number `r : ℝ` in `ℂ`. -/
theorem exists_real_zarhinEigenvalue_of_mem_zarhinFixedSubfield
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1)
    {f : hA.transcendentalEndSubalgebra}
    (hf : @Membership.mem _ _
      (@SetLike.instMembership _ _
        (@Subfield.instSetLike _ (hA.zarhinField heff hh20).toDivisionRing))
      (hA.zarhinFixedSubfield heff hh20) f) :
    ∃ r : ℝ, hA.zarhinEigenvalue hh20 f = r :=
  ⟨(hA.zarhinEigenvalue hh20 f).re,
    Complex.ext rfl (by
      simp [hA.zarhinEigenvalue_im_eq_zero_of_mem_zarhinFixedSubfield heff hh20 hf])⟩

/-- **Zarhin's theorem (part 3e): totally real vs. CM dichotomy.** Either `E₀ = ⊤` (`E` is totally
real under `λ`, fixed by the Rosati involution) or `[E : E₀] = 2` (`E` is a quadratic CM extension
of `E₀`). -/
theorem zarhinFixedSubfield_eq_top_or_finrank_eq_two
    (hA : IsAmpleHodgePairing hℚ hℂ hs hn Q ℓ)
    (heff : hs.IsEffective) (hh20 : hs.hodgeNumber 2 = 1) :
    let instF : Field hA.transcendentalEndSubalgebra := hA.zarhinField heff hh20
    hA.zarhinFixedSubfield heff hh20 = ⊤ ∨
      @Module.finrank (hA.zarhinFixedSubfield heff hh20) hA.transcendentalEndSubalgebra
        (@Subfield.toField _ instF (hA.zarhinFixedSubfield heff hh20)).toSemiring
        instF.toAddCommGroup.toAddCommMonoid
        (@Subfield.toAlgebra _ instF (hA.zarhinFixedSubfield heff hh20)).toModule = 2 := by
  intro instF
  have hchar0 : CharZero hA.transcendentalEndSubalgebra :=
    { cast_injective := fun m k hmk ↦ by
        have h := congrArg (hA.zarhinEigenvalue hh20) hmk
        rw [map_natCast, map_natCast] at h
        exact Nat.cast_injective h }
  let σ : @RingHom hA.transcendentalEndSubalgebra hA.transcendentalEndSubalgebra
      instF.toNonAssocSemiring instF.toNonAssocSemiring :=
    { toFun := hA.transcendentalPolarization.rosatiInvolution
      map_one' := hA.transcendentalPolarization.rosatiInvolution_one
      map_mul' := fun x y ↦ by
        change hA.transcendentalPolarization.rosatiInvolution (x * y) =
          hA.transcendentalPolarization.rosatiInvolution x *
            hA.transcendentalPolarization.rosatiInvolution y
        rw [hA.transcendentalPolarization.rosatiInvolution_mul,
          hA.mul_comm_transcendentalEndSubalgebra heff hh20]
      map_zero' := map_zero hA.transcendentalPolarization.rosatiInvolution
      map_add' := fun x y ↦ map_add hA.transcendentalPolarization.rosatiInvolution x y }
  exact @field_involutive_dichotomy hA.transcendentalEndSubalgebra instF hchar0 σ
    (fun f ↦ hA.transcendentalPolarization.rosatiInvolution_rosatiInvolution f)
    (hA.zarhinFixedSubfield heff hh20)
    (fun f ↦ hA.mem_zarhinFixedSubfield_iff heff hh20)

end K3Type

end IsAmpleHodgePairing

end Zarhin

end PaperLib.AlgebraicGeometry.HodgeStructure
