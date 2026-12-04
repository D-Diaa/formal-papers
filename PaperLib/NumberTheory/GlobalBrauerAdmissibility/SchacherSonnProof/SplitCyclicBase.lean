module

public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CoprimeActions
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CubicKummerExtensions
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.CyclicLocalCharacters
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.IdelicPigeonhole
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.SchacherSonnProof.ShafarevichSplitting

import TauCeti.NumberTheory.ClassFieldTheory.Local.Reciprocity
import TauCeti.NumberTheory.ClassFieldTheory.Local.Unramified
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.LocalGlobal.DecompositionGroup
import TauCeti.RingTheory.DedekindDomain.AdicValuation.InertiaDegree

/-!
# Split Cyclic-Over-Base Realization and Metacyclic $p$-Group Realization

This module implements the Shafarevich–Sonn cyclic-by-base global realization engine and realizes
every finite metacyclic $p$-group over $\mathbb{Q}$ with Schacher's double Sylow places, total
reality, and prescribed unramifiedness:

1. **General split cyclic prime-power realization over a totally real Galois base**
   (`exists_split_cyclic_primePow_over_base`):
   given a finite totally real Galois extension `K / ℚ` inside `SeparableClosure ℚ` unramified at a
   prime `p` and an action `ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ m)))`, constructs
   a totally real Galois extension `L / ℚ` containing `K` with
   `Gal(L/ℚ) ≃* Multiplicative (ZMod (p ^ m)) ⋊[ψ] (K ≃ₐ[ℚ] K)` compatible with restriction to `K`
   such that:
   - every rational prime `r ∈ B` splits completely in `L / K` (`e = 1, f = 1`), hence remains
     unramified in `L / ℚ` whenever `K` is unramified at `r`;
   - at two distinct Chebotarev primes `q₁ ≠ q₂` outside `B` with prescribed Frobenius `σ₀` in
     `Gal(K/ℚ)`, `L / K` is totally ramified of degree `p ^ m`, so every prime `w'` of `L` above
     `q₁, q₂` has local degree `p ^ m * orderOf σ₀`.
2. **Metacyclic $p$-group realization over $\mathbb{Q}$**
   (`exists_metacyclic_pGroup_realization`):
   combines `exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic`,
   `exists_cyclic_primePow_subfield_unramified`, `exists_split_cyclic_primePow_over_base`, and
   `exists_subfield_of_surjective` to realize every finite metacyclic $p$-group ($p$ any prime,
   including $p = 2$) as a totally real Galois extension `L / ℚ` unramified at `B` satisfying
   `HasDoubleSylowPlaces L`.

## Main declarations

- `TauCeti.Algebra.SchacherSonnProof.exists_split_cyclic_primePow_over_base`
- `TauCeti.Algebra.SchacherSonnProof.exists_metacyclic_pGroup_realization`
-/

public section
noncomputable section

open IntermediateField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module NumberField
open scoped NumberField AdeleGaloisAction AdicCompletionExtension Pointwise ValuativeRel

namespace TauCeti.Algebra.SchacherSonnProof

open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields

section SplitCyclicBase

private def mulAutMultiplicativeZModEquivUnitsLocal (N : ℕ) :
    MulAut (Multiplicative (ZMod N)) ≃* (ZMod N)ˣ :=
  (MulAutMultiplicative (ZMod N)).trans (ZMod.AddAutEquivUnits N).toMultiplicative

private lemma zmod_mul_apply_of_mulAut (N : ℕ)
    (f : MulAut (Multiplicative (ZMod N))) (x : Multiplicative (ZMod N)) :
    f x = Multiplicative.ofAdd
      ((mulAutMultiplicativeZModEquivUnitsLocal N f : ZMod N) * x.toAdd) := by
  obtain ⟨u, rfl⟩ := (mulAutMultiplicativeZModEquivUnitsLocal N).symm.surjective f
  rw [MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  rw [toAdd_ofAdd]
  change (((ZMod.AddAutEquivUnits N).symm (Additive.ofMul u)) x.toAdd) = (u : ZMod N) * x.toAdd
  simp [Units.smul_def]

private lemma zmod_pow_eq_mul_ofAdd {N : ℕ} (x : Multiplicative (ZMod N)) (q : ℕ) :
    x ^ q = Multiplicative.ofAdd ((q : ZMod N) * x.toAdd) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul]

/-- Canonical `MulDistribMulAction` attached to `ψ : G →* MulAut M`. -/
@[instance_reducible]
def mulDistribMulActionOfMulAut {G M : Type*} [Group G] [CommGroup M]
    (ψ : G →* MulAut M) : MulDistribMulAction G M where
  smul g m := ψ g m
  one_smul m := by change ψ 1 m = m; rw [map_one, MulAut.one_apply]
  mul_smul g₁ g₂ m := by change ψ (g₁ * g₂) m = ψ g₁ (ψ g₂ m); rw [map_mul, MulAut.mul_apply]
  smul_mul g m₁ m₂ := map_mul (ψ g) m₁ m₂
  smul_one g := map_one (ψ g)

private lemma toMulAut_mulDistribMulActionOfMulAut {G M : Type*} [Group G] [CommGroup M]
    (ψ : G →* MulAut M) :
    @MulDistribMulAction.toMulAut G M _ _ (mulDistribMulActionOfMulAut ψ) = ψ := by
  ext g m
  rfl

private lemma adicCompletionIntegersUnitsCongr_congr_eq
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {σ₁ σ₂ : K ≃ₐ[ℚ] K} (hσ : σ₁ = σ₂)
    {w w' : HeightOneSpectrum (𝓞 K)} (h₁ : w'.asIdeal = σ₁ • w.asIdeal)
    (h₂ : w'.asIdeal = σ₂ • w.asIdeal) (u : (w.adicCompletionIntegers K)ˣ) :
    adicCompletionIntegersUnitsCongr σ₁ h₁ u = adicCompletionIntegersUnitsCongr σ₂ h₂ u := by
  subst hσ
  rfl

private lemma stabilizer_cyclic_of_isUnramifiedAtPrime
    {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {q : ℕ} (hq : q.Prime) (hunr : _root_.Algebra.IsUnramifiedIn (𝓞 K) (Ideal.span {(q : ℤ)}))
    (w : HeightOneSpectrum (𝓞 K))
    [hw_over : w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal]
    {σ₀ : K ≃ₐ[ℚ] K} (hfrob : IsArithFrobAt (𝓞 ℚ) σ₀ w.asIdeal) :
    MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal = Subgroup.zpowers σ₀ ∧
    Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal) = orderOf σ₀ ∧
    Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w.adicCompletion K) = orderOf σ₀ ∧
    w.asIdeal.inertiaDeg (𝓞 ℚ) = orderOf σ₀ := by
  have _ : w.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) :=
    (liesOver_span_iff_liesOver_ratPrimePlace hq w.asIdeal).mpr hw_over
  have heZ : w.asIdeal.ramificationIdx ℤ = 1 :=
    _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hunr ‹_›
  have heQ : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    (Ideal.ramificationIdx_ringOfIntegers_rat_eq_int w.asIdeal).trans heZ
  have _ : _root_.Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
    (Ideal.ramificationIdx_eq_one_iff (R := 𝓞 ℚ) (q := w.asIdeal)).mp heQ
  have hinert : w.asIdeal.inertiaDeg (𝓞 ℚ) = orderOf σ₀ :=
    (Ideal.orderOf_eq_inertiaDeg_of_isArithFrobAt w.asIdeal hfrob).symm
  have hcard_stab : Nat.card (MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal) = orderOf σ₀ := by
    rw [Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (R := 𝓞 ℚ) w.asIdeal,
      heQ, one_mul, hinert]
  have hle : Subgroup.zpowers σ₀ ≤ MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal :=
    Subgroup.zpowers_le.mpr hfrob.mem_stabilizer
  have hstab_eq : MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal = Subgroup.zpowers σ₀ :=
    (Subgroup.eq_of_le_of_card_ge hle
      (by rw [Nat.card_zpowers, hcard_stab])).symm
  have hfin_loc : Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w.adicCompletion K) =
      orderOf σ₀ := by
    rw [← (ratPrimePlace q hq).card_stabilizer_eq_finrank_adicCompletion w, hcard_stab]
  exact ⟨hstab_eq, hcard_stab, hfin_loc, hinert⟩

private lemma local_tame_character_adicCompletionIntegersUnitsCongr
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {q : ℕ} (hq : q.Prime) (w : HeightOneSpectrum (𝓞 K))
    [hw_over : w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal]
    {τ : K ≃ₐ[ℚ] K} (hτ : IsArithFrobAt (𝓞 ℚ) τ w.asIdeal)
    {G : Type*} [CommGroup G] (χ : 𝓀[w.adicCompletion K]ˣ →* G)
    (u : (w.adicCompletionIntegers K)ˣ) :
    let hstab : w.asIdeal = τ • w.asIdeal :=
      (MulAction.mem_stabilizer_iff.mp hτ.mem_stabilizer).symm
    χ (adicCompletionIntegersUnitsToResidueUnits w
      (adicCompletionIntegersUnitsCongr τ hstab u)) =
      (χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ q := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  intro hstab
  have hraw := local_tame_character_stabilizer_frobenius_pow hq w hτ χ u
  dsimp only at hraw
  refine Eq.trans ?_ hraw
  congr 2
  apply Units.ext
  apply Subtype.ext
  exact coe_adicCompletionIntegersUnitsCongr τ hstab u

private lemma stabilizer_frobenius_pow_of_natPow
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {q : ℕ} (hq : q.Prime) (w : HeightOneSpectrum (𝓞 K))
    [hw_over : w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal]
    {σ₀ : K ≃ₐ[ℚ] K} (hfrob : IsArithFrobAt (𝓞 ℚ) σ₀ w.asIdeal)
    {G : Type*} [CommGroup G] (χ : 𝓀[w.adicCompletion K]ˣ →* G)
    (k : ℕ) (hstab_k : w.asIdeal = (σ₀ ^ k) • w.asIdeal)
    (u : (w.adicCompletionIntegers K)ˣ) :
    χ (adicCompletionIntegersUnitsToResidueUnits w
      (adicCompletionIntegersUnitsCongr (σ₀ ^ k) hstab_k u)) =
      (χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ (q ^ k) := by
  induction k generalizing u with
  | zero =>
    have h1 := adicCompletionIntegersUnitsCongr_congr_eq (pow_zero σ₀) hstab_k (by simp) u
    have h2 : adicCompletionIntegersUnitsCongr (1 : K ≃ₐ[ℚ] K) (by simp) u = u :=
      MulEquiv.congr_fun adicCompletionIntegersUnitsCongr_one u
    have h0 := h1.trans h2
    have hL : χ (adicCompletionIntegersUnitsToResidueUnits w
        (adicCompletionIntegersUnitsCongr (σ₀ ^ 0) hstab_k u)) =
        χ (adicCompletionIntegersUnitsToResidueUnits w u) :=
      congrArg (fun x ↦ χ (adicCompletionIntegersUnitsToResidueUnits w x)) h0
    have hR : χ (adicCompletionIntegersUnitsToResidueUnits w u) =
        (χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ (q ^ 0) :=
      (pow_one (χ (adicCompletionIntegersUnitsToResidueUnits w u))).symm
    exact hL.trans hR
  | succ k ih =>
    have hstab1 : w.asIdeal = σ₀ • w.asIdeal :=
      (MulAction.mem_stabilizer_iff.mp hfrob.mem_stabilizer).symm
    have hstabk : w.asIdeal = (σ₀ ^ k) • w.asIdeal :=
      (MulAction.mem_stabilizer_iff.mp
        ((MulAction.stabilizer (K ≃ₐ[ℚ] K) w.asIdeal).pow_mem hfrob.mem_stabilizer k)).symm
    have hmul : σ₀ ^ (k + 1) = σ₀ * σ₀ ^ k := pow_succ' σ₀ k
    have hstab_mul : w.asIdeal = (σ₀ * σ₀ ^ k) • w.asIdeal := by
      rw [mul_smul, ← hstabk, ← hstab1]
    have h1 := adicCompletionIntegersUnitsCongr_congr_eq hmul hstab_k hstab_mul u
    have htr :=
      MulEquiv.congr_fun (adicCompletionIntegersUnitsCongr_trans (σ₀ ^ k) σ₀ hstabk hstab1) u
    have h2 : adicCompletionIntegersUnitsCongr (σ₀ * σ₀ ^ k) hstab_mul u =
        adicCompletionIntegersUnitsCongr σ₀ hstab1
          (adicCompletionIntegersUnitsCongr (σ₀ ^ k) hstabk u) :=
      htr.symm
    have hL : χ (adicCompletionIntegersUnitsToResidueUnits w
        (adicCompletionIntegersUnitsCongr (σ₀ ^ (k + 1)) hstab_k u)) =
        χ (adicCompletionIntegersUnitsToResidueUnits w
          (adicCompletionIntegersUnitsCongr σ₀ hstab1
            (adicCompletionIntegersUnitsCongr (σ₀ ^ k) hstabk u))) :=
      congrArg (fun x ↦ χ (adicCompletionIntegersUnitsToResidueUnits w x)) (h1.trans h2)
    have hstep1 := local_tame_character_adicCompletionIntegersUnitsCongr hq w hfrob χ
      (adicCompletionIntegersUnitsCongr (σ₀ ^ k) hstabk u)
    have hstep2 := congrArg (· ^ q) (ih hstabk u)
    have hR : ((χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ (q ^ k)) ^ q =
        (χ (adicCompletionIntegersUnitsToResidueUnits w u)) ^ (q ^ (k + 1)) := by
      let y : G := χ (adicCompletionIntegersUnitsToResidueUnits w u)
      change (y ^ (q ^ k)) ^ q = y ^ (q ^ (k + 1))
      rw [← pow_mul, ← pow_succ]
    exact hL.trans (hstep1.trans (hstep2.trans hR))

private lemma dvd_card_residueField_sub_one_of_unit_eq
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {q : ℕ} (hq : q.Prime) (hunr : IsUnramifiedAtPrime K q)
    (w : HeightOneSpectrum (𝓞 K))
    [hw_over : w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal]
    {σ₀ : K ≃ₐ[ℚ] K} (hfrob : IsArithFrobAt (𝓞 ℚ) σ₀ w.asIdeal)
    {M : ℕ} (u₀ : (ZMod M)ˣ)
    (hu₀_ord : u₀ ^ orderOf σ₀ = 1) (hq_mod : ((q : ℕ) : ZMod M) = (u₀ : ZMod M)) :
    M ∣ Nat.card 𝓀[w.adicCompletion K] - 1 := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite (𝓞 ℚ ⧸ (ratPrimePlace q hq).asIdeal) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimePlace q hq).ne_bot
  obtain ⟨-, -, -, hinert⟩ :=
    stabilizer_cyclic_of_isUnramifiedAtPrime hq ((isUnramifiedAtPrime_iff K q).mp hunr) w hfrob
  have hcard_rat : Nat.card 𝓀[(ratPrimePlace q hq).adicCompletion ℚ] = q := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm]
    exact absNorm_ratPrimePlace q hq
  have hcard_K : Nat.card 𝓀[w.adicCompletion K] = q ^ orderOf σ₀ := by
    rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_pow_inertiaDeg (K := ℚ) (L := K)
      (ratPrimePlace q hq) w, hcard_rat, hinert]
  rw [hcard_K]
  have hpos : 1 ≤ q ^ orderOf σ₀ := one_le_pow₀ hq.pos
  have hcast : (((q ^ orderOf σ₀ - 1 : ℕ) : ZMod M)) = 0 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, hq_mod, ← Units.val_pow_eq_pow_val, hu₀_ord,
      Units.val_one, Nat.cast_one, sub_self]
  exact (ZMod.natCast_eq_zero_iff (q ^ orderOf σ₀ - 1) M).mp hcast

private lemma adicCompletion_finrank_eq_index_normGroup
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L]
    (hKL : K ≤ L)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    (w : HeightOneSpectrum (𝓞 K))
    (w' : HeightOneSpectrum (𝓞 L))
    [let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
     w'.asIdeal.LiesOver w.asIdeal] :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    let _ : NumberField K := NumberField.of_module_finite ℚ K
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    Module.finrank (w.adicCompletion K) (w'.adicCompletion L) =
      (TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L)).index ∧
    w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) =
      Module.finrank (w.adicCompletion K) (w'.adicCompletion L) := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsAbelianGalois K L := hKL_ab
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 K) (𝓞 L) L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : FaithfulSMul (𝓞 K) (𝓞 L) :=
    FaithfulSMul.of_field_isFractionRing (𝓞 K) (𝓞 L) K L
  have _ : Finite (𝓞 K ⧸ w.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w.ne_bot
  have _ : Finite (𝓞 L ⧸ w'.asIdeal) := Ring.HasFiniteQuotients.finiteQuotient w'.ne_bot
  have _ : IsAbelianGalois (w.adicCompletion K) (w'.adicCompletion L) :=
    HeightOneSpectrum.isAbelianGalois_adicCompletion w w'
  open scoped IsMulCommutative in
  have hidx : Module.finrank (w.adicCompletion K) (w'.adicCompletion L) =
      (TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L)).index :=
    (index_normGroup_of_isMulCommutative (w.adicCompletion K) (w'.adicCompletion L)).symm
  have hmul : w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) =
      Module.finrank (w.adicCompletion K) (w'.adicCompletion L) := by
    have h := TauCeti.ramificationIndex_mul_inertiaDegree
      (w.adicCompletion K) (w'.adicCompletion L)
    rw [HeightOneSpectrum.ramificationIndex_adicCompletion w w',
      TauCeti.inertiaDegree_def, HeightOneSpectrum.finrank_residueField_adicCompletion w w'] at h
    exact h
  exact ⟨hidx, hmul⟩

private lemma splitsCompletely_of_adicCompletion_units_killed
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L]
    (hKL : K ≤ L)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hloc_norm : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hkilled : ∀ u : (w.adicCompletion K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (w' : HeightOneSpectrum (𝓞 L))
    [let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
     w'.asIdeal.LiesOver w.asIdeal] :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 ∧
    Module.finrank (w.adicCompletion K) (w'.adicCompletion L) = 1 := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  obtain ⟨hidx, hmul⟩ := adicCompletion_finrank_eq_index_normGroup hKL hKL_ab w w'
  have hnorm_top : TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    exact (hloc_norm w w' u).mpr (hkilled u)
  have hdeg1 : Module.finrank (w.adicCompletion K) (w'.adicCompletion L) = 1 := by
    rw [hidx, hnorm_top, Subgroup.index_top]
  have hprod : w'.asIdeal.ramificationIdx (𝓞 K) * w'.asIdeal.inertiaDeg (𝓞 K) = 1 :=
    hmul.trans hdeg1
  exact ⟨Nat.eq_one_of_mul_eq_one_right hprod, Nat.eq_one_of_mul_eq_one_left hprod, hdeg1⟩

private lemma totallyRamified_of_surjective_local_units
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K]
    [FiniteDimensional ℚ L]
    (hKL : K ≤ L)
    {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M)
    (hloc_norm : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    (w : HeightOneSpectrum (𝓞 K))
    (hsurj_loc : Function.Surjective (fun u : (w.adicCompletionIntegers K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u))))
    (w' : HeightOneSpectrum (𝓞 L))
    [let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
     w'.asIdeal.LiesOver w.asIdeal] :
    let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
    Module.finrank (w.adicCompletion K) (w'.adicCompletion L) = Nat.card M := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  obtain ⟨hidx_eq, -⟩ := adicCompletion_finrank_eq_index_normGroup hKL hKL_ab w w'
  let f_loc : (w.adicCompletion K)ˣ →* M :=
    Φ.toMonoidHom.comp ((QuotientGroup.mk' _).comp (IdeleGroup.ofAdicCompletion (𝓞 K) K w))
  have hf_surj : Function.Surjective f_loc := fun m ↦ by
    obtain ⟨u, hu⟩ := hsurj_loc m
    exact ⟨adicCompletionIntegersUnitToUnit w u, hu⟩
  have hf_ker : f_loc.ker = TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) := by
    ext u
    rw [MonoidHom.mem_ker]
    exact (hloc_norm w w' u).symm
  have hidx :
      (TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L)).index = Nat.card M := by
    rw [← hf_ker, Subgroup.index,
      Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f_loc hf_surj).toEquiv]
  exact hidx_eq.trans hidx

private lemma isTotallyReal_of_isUnramifiedAtInfinitePlaces_tower
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [FiniteDimensional ℚ L]
    (hKL : K ≤ L)
    (hK_real : IsTotallyReal K)
    (hunr_inf : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := NumberField.of_module_finite ℚ L
      IsUnramifiedAtInfinitePlaces K L) :
    IsTotallyReal L := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  rw [isTotallyReal_iff] at hK_real ⊢
  intro w
  have hw : w.IsUnramified K := hunr_inf.isUnramified w
  have hmult : NumberField.InfinitePlace.mult w = 1 := by
    rw [← hw.eq]
    have hrealK : (w.comap (algebraMap K L)).IsReal := hK_real (w.comap (algebraMap K L))
    simp [NumberField.InfinitePlace.mult, hrealK]
  by_contra hnr
  have h2 : NumberField.InfinitePlace.mult w = 2 := by
    simp [NumberField.InfinitePlace.mult, hnr]
  omega

private lemma surjective_of_eq_localHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))} {M : Type} [CommGroup M]
    [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M) (ψ : EquivariantLocalUnitsHom K S M)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set _))
    (heq : ∀ u : (w.adicCompletionIntegers K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = ψ.toLocalHom w hw u)
    (hsurj : Function.Surjective (ψ.toLocalHom w hw)) :
    Function.Surjective (fun u : (w.adicCompletionIntegers K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u))) := by
  intro z
  obtain ⟨u, hu⟩ := hsurj z
  exact ⟨u, (heq u).trans hu⟩

private lemma surjective_inv_of_eq_localHom
    {K : IntermediateField ℚ (SeparableClosure ℚ)} [FiniteDimensional ℚ K]
    {S : Finset (HeightOneSpectrum (𝓞 ℚ))} {M : Type} [CommGroup M]
    [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (Φ : EquivariantIdeleClassHom K M) (ψ : EquivariantLocalUnitsHom K S M)
    (w : HeightOneSpectrum (𝓞 K)) (hw : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set _))
    (heq : ∀ u : (w.adicCompletionIntegers K)ˣ,
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u)) = ψ⁻¹.toLocalHom w hw u)
    (hsurj : Function.Surjective (ψ.toLocalHom w hw)) :
    Function.Surjective (fun u : (w.adicCompletionIntegers K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w
        (adicCompletionIntegersUnitToUnit w u))) := by
  intro z
  obtain ⟨u, hu⟩ := hsurj z⁻¹
  exact ⟨u, (heq u).trans (by change (ψ.toLocalHom w hw u)⁻¹ = z; rw [hu, inv_inv])⟩

private lemma exists_localUnit_step_of_chebotarev
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    {p : ℕ} (hp : p.Prime) (m : ℕ)
    (ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ m))))
    (σ₀ : K ≃ₐ[ℚ] K)
    (u₀ : (ZMod (p ^ m))ˣ)
    (hu₀_eq : u₀ = mulAutMultiplicativeZModEquivUnitsLocal (p ^ m) (ψ σ₀))
    (hu₀_ord : u₀ ^ orderOf σ₀ = 1)
    {q : ℕ} (hq : q.Prime) (hq_unr : IsUnramifiedAtPrime K q)
    (hq_mod : ((q : ℕ) : ZMod (p ^ m)) = (u₀ : ZMod (p ^ m)))
    (hq_frob : ∃ w : HeightOneSpectrum (𝓞 K),
      w.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧ IsArithFrobAt (𝓞 ℚ) σ₀ w.asIdeal) :
    let _ : MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ m))) :=
      mulDistribMulActionOfMulAut ψ
    ∃ (w₀ : HeightOneSpectrum (𝓞 K))
      (ψ_n : EquivariantLocalUnitsHom K {ratPrimePlace q hq} (Multiplicative (ZMod (p ^ m)))),
      w₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal ∧
      IsArithFrobAt (𝓞 ℚ) σ₀ w₀.asIdeal ∧
      ∀ (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
        (({ratPrimePlace q hq} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))),
        Function.Surjective (ψ_n.toLocalHom w₀ hw₀_mem) := by
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : MulDistribMulAction (K ≃ₐ[ℚ] K) (Multiplicative (ZMod (p ^ m))) :=
    mulDistribMulActionOfMulAut ψ
  have hpm_pos : 1 ≤ p ^ m := one_le_pow₀ hp.pos
  obtain ⟨w₀, hw₀_over, hfrob₀⟩ := hq_frob
  have _ : w₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal := hw₀_over
  have hw₀_under : w₀.under (𝓞 ℚ) = ratPrimePlace q hq := under_eq_iff_liesOver.mpr hw₀_over
  have hdvd_card : p ^ m ∣ Nat.card 𝓀[w₀.adicCompletion K] - 1 :=
    dvd_card_residueField_sub_one_of_unit_eq hq hq_unr w₀ hfrob₀ u₀ hu₀_ord hq_mod
  obtain ⟨χ₀, hχ₀_surj, hχ₀_open⟩ :=
    exists_surjective_local_tame_character w₀ hpm_pos hdvd_card
  let φ₀ := χ₀.comp (adicCompletionIntegersUnitsToResidueUnits w₀)
  obtain ⟨hstab_eq, -, -, -⟩ :=
    stabilizer_cyclic_of_isUnramifiedAtPrime hq ((isUnramifiedAtPrime_iff K q).mp hq_unr) w₀ hfrob₀
  have hstab_equiv : ∀ (d : MulAction.stabilizer (K ≃ₐ[ℚ] K) w₀.asIdeal)
      (u : (w₀.adicCompletionIntegers K)ˣ),
      φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp d.2).symm u) = (d : K ≃ₐ[ℚ] K) • φ₀ u := by
    intro d u
    have hd_zpow : (d : K ≃ₐ[ℚ] K) ∈ Subgroup.zpowers σ₀ := hstab_eq ▸ d.2
    have hord_pos : 0 < orderOf σ₀ := orderOf_pos σ₀
    obtain ⟨k, _, hdk⟩ : ∃ k : ℕ, k < orderOf σ₀ ∧ σ₀ ^ k = (d : K ≃ₐ[ℚ] K) := by
      obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hd_zpow
      let k := (z % (orderOf σ₀ : ℤ)).toNat
      have hnonneg : 0 ≤ z % (orderOf σ₀ : ℤ) :=
        Int.emod_nonneg z (Int.natCast_ne_zero.mpr hord_pos.ne')
      have hlt_int : z % (orderOf σ₀ : ℤ) < (orderOf σ₀ : ℤ) :=
        Int.emod_lt_of_pos z (Int.natCast_pos.mpr hord_pos)
      refine ⟨k, by omega, ?_⟩
      rw [← hz]
      have hmod_eq : σ₀ ^ z = σ₀ ^ (z % (orderOf σ₀ : ℤ)) :=
        zpow_eq_zpow_emod z (pow_orderOf_eq_one σ₀)
      rw [hmod_eq, ← Int.toNat_of_nonneg hnonneg, zpow_natCast]
    have hstab_k : w₀.asIdeal = (σ₀ ^ k) • w₀.asIdeal := by
      rw [hdk]; exact (MulAction.mem_stabilizer_iff.mp d.2).symm
    have hcongr_eq := adicCompletionIntegersUnitsCongr_congr_eq hdk.symm
      (MulAction.mem_stabilizer_iff.mp d.2).symm hstab_k u
    have hLHS : φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
        (MulAction.mem_stabilizer_iff.mp d.2).symm u) =
        (φ₀ u) ^ (q ^ k) := by
      have h1 : φ₀ (adicCompletionIntegersUnitsCongr (d : K ≃ₐ[ℚ] K)
          (MulAction.mem_stabilizer_iff.mp d.2).symm u) =
          φ₀ (adicCompletionIntegersUnitsCongr (σ₀ ^ k) hstab_k u) := congrArg φ₀ hcongr_eq
      exact h1.trans (stabilizer_frobenius_pow_of_natPow hq w₀ hfrob₀ χ₀ k hstab_k u)
    have hRHS : (d : K ≃ₐ[ℚ] K) • φ₀ u = ψ (d : K ≃ₐ[ℚ] K) (φ₀ u) := rfl
    have hRHS2 : ψ (d : K ≃ₐ[ℚ] K) (φ₀ u) =
        Multiplicative.ofAdd
          ((mulAutMultiplicativeZModEquivUnitsLocal (p ^ m) (ψ (d : K ≃ₐ[ℚ] K)) : ZMod (p ^ m)) *
            (φ₀ u).toAdd) :=
      zmod_mul_apply_of_mulAut (p ^ m) (ψ (d : K ≃ₐ[ℚ] K)) (φ₀ u)
    have hLHS2 : (φ₀ u) ^ (q ^ k) =
        Multiplicative.ofAdd (((q ^ k : ℕ) : ZMod (p ^ m)) * (φ₀ u).toAdd) :=
      zmod_pow_eq_mul_ofAdd (φ₀ u) (q ^ k)
    have hcoeff : ((q ^ k : ℕ) : ZMod (p ^ m)) =
        (mulAutMultiplicativeZModEquivUnitsLocal (p ^ m) (ψ (d : K ≃ₐ[ℚ] K)) : ZMod (p ^ m)) := by
      rw [← hdk, map_pow, map_pow, Nat.cast_pow, hq_mod, hu₀_eq, Units.val_pow_eq_pow_val]
    exact (hLHS.trans (hLHS2.trans (by rw [hcoeff, ← hRHS2]))).trans hRHS.symm
  let ψ_n := EquivariantLocalUnitsHom.coindOfStabilizer w₀ hw₀_under φ₀ hχ₀_open hstab_equiv
  refine ⟨w₀, ψ_n, hw₀_over, hfrob₀, fun hw₀_mem ↦ ?_⟩
  intro z
  obtain ⟨u, hu⟩ := hχ₀_surj z
  refine ⟨u, ?_⟩
  rw [EquivariantLocalUnitsHom.coindOfStabilizer_apply_self]
  exact hu

private lemma local_finrank_eq_of_surjective_local_units
    {K L : IntermediateField ℚ (SeparableClosure ℚ)}
    [FiniteDimensional ℚ K] [IsGalois ℚ K] [FiniteDimensional ℚ L] [IsGalois ℚ L]
    (hKL : K ≤ L)
    {p m : ℕ} {M : Type} [CommGroup M] [MulDistribMulAction (K ≃ₐ[ℚ] K) M]
    (hcard_M : Nat.card M = p ^ m)
    (Φ : EquivariantIdeleClassHom K M)
    (hloc_norm : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      ∀ (w : HeightOneSpectrum (𝓞 K)) (w' : HeightOneSpectrum (𝓞 L))
        [w'.asIdeal.LiesOver w.asIdeal] (u : (w.adicCompletion K)ˣ),
        u ∈ TauCeti.normGroup (w.adicCompletion K) (w'.adicCompletion L) ↔
          Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w u) = 1)
    (hKL_ab : let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      IsAbelianGalois K L)
    {q : ℕ} (hq : q.Prime) (hq_unr : IsUnramifiedAtPrime K q)
    {σ₀ : K ≃ₐ[ℚ] K} (w₀ : HeightOneSpectrum (𝓞 K))
    (hw₀_over : w₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal)
    (hfrob₀ : IsArithFrobAt (𝓞 ℚ) σ₀ w₀.asIdeal)
    (hsurj_loc : Function.Surjective (fun u : (w₀.adicCompletionIntegers K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₀
        (adicCompletionIntegersUnitToUnit w₀ u))))
    (w' : HeightOneSpectrum (𝓞 L))
    [w'.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal] :
    let _ : NumberField L := NumberField.of_module_finite ℚ L
    Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w'.adicCompletion L) =
      p ^ m * orderOf σ₀ := by
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : IsAbelianGalois K L := hKL_ab
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : w₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal := hw₀_over
  obtain ⟨w'₀, hw'₀⟩ := HeightOneSpectrum.under_surjective (𝓞 K) (𝓞 L) w₀
  have _ : w'₀.asIdeal.LiesOver w₀.asIdeal := ⟨congrArg HeightOneSpectrum.asIdeal hw'₀.symm⟩
  have _ : w'₀.asIdeal.LiesOver (ratPrimePlace q hq).asIdeal :=
    Ideal.LiesOver.trans w'₀.asIdeal w₀.asIdeal (ratPrimePlace q hq).asIdeal
  have _ : IsScalarTower ((ratPrimePlace q hq).adicCompletion ℚ) (w₀.adicCompletion K)
      (w'₀.adicCompletion L) :=
    IsScalarTower.of_algebraMap_eq fun x ↦ by
      rw [(ratPrimePlace q hq).algebraMap_eq_completionAlgHom w₀,
        w₀.algebraMap_eq_completionAlgHom w'₀,
        (ratPrimePlace q hq).algebraMap_eq_completionAlgHom w'₀,
        ← (ratPrimePlace q hq).completionAlgHom_comp w₀ w'₀]
      rfl
  have _ : Module.Free ((ratPrimePlace q hq).adicCompletion ℚ) (w₀.adicCompletion K) :=
    Module.Free.of_divisionRing _ _
  have _ : Module.Free (w₀.adicCompletion K) (w'₀.adicCompletion L) :=
    Module.Free.of_divisionRing _ _
  have htop_deg : Module.finrank (w₀.adicCompletion K) (w'₀.adicCompletion L) = p ^ m := by
    rw [totallyRamified_of_surjective_local_units hKL Φ hloc_norm hKL_ab w₀ hsurj_loc w'₀, hcard_M]
  obtain ⟨-, -, hbot_deg, -⟩ :=
    stabilizer_cyclic_of_isUnramifiedAtPrime hq ((isUnramifiedAtPrime_iff K q).mp hq_unr) w₀ hfrob₀
  have hdeg_w'₀ :
      Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w'₀.adicCompletion L) =
        p ^ m * orderOf σ₀ := by
    rw [← @Module.finrank_mul_finrank ((ratPrimePlace q hq).adicCompletion ℚ)
      (w₀.adicCompletion K) (w'₀.adicCompletion L) _ _ _ _ _ _ _ _ _,
      hbot_deg, htop_deg, mul_comm]
  have hdeg_w'₀' :
      Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) w'₀.asIdeal) = p ^ m * orderOf σ₀ := by
    rwa [← (ratPrimePlace q hq).card_stabilizer_eq_finrank_adicCompletion w'₀] at hdeg_w'₀
  dsimp only
  rw [← (ratPrimePlace q hq).card_stabilizer_eq_finrank_adicCompletion w',
    Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (G := L ≃ₐ[ℚ] L) (R := 𝓞 ℚ) w'.asIdeal]
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (ratPrimePlace q hq).asIdeal
    w'₀.asIdeal w'.asIdeal (L ≃ₐ[ℚ] L)
  rw [← hτ, Ideal.ramificationIdx_smul, Ideal.inertiaDeg_smul,
    ← Ideal.card_stabilizer_eq_ramificationIdx_mul_inertiaDeg (G := L ≃ₐ[ℚ] L)
      (R := 𝓞 ℚ) w'₀.asIdeal]
  exact hdeg_w'₀'

/-- **General split cyclic prime-power realization over a totally real Galois base**:
given a finite totally real Galois extension `K / ℚ` inside `SeparableClosure ℚ` unramified at a
prime `p`, an action `ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ m)))`, a prescribed
element `σ₀ : K ≃ₐ[ℚ] K`, and a finite set `B : Finset ℕ` of primes, there exist a finite totally
real Galois extension `L / ℚ` with `K ≤ L` and `[L : K] = p ^ m`, an isomorphism
`e : Multiplicative (ZMod (p ^ m)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L)` compatible with restriction
to `K`, and two distinct primes `q₁ ≠ q₂` outside `B` unramified in `K` such that:
1. for every prime `r ∈ B` and every height-one prime `w'` of `𝓞 L` above `ratPrimePlace r hr`,
   `w'` has relative ramification index `1` and relative inertia degree `1` over `𝓞 K` (and if `K`
   is unramified at `r`, then `L` is unramified at `r`);
2. for `q ∈ {q₁, q₂}` and every height-one prime `w'` of `𝓞 L` above `ratPrimePlace q hq`,
   `Module.finrank ((ratPrimePlace q hq).adicCompletion ℚ) (w'.adicCompletion L) =
     p ^ m * orderOf σ₀`. -/
theorem exists_split_cyclic_primePow_over_base
    (K : IntermediateField ℚ (SeparableClosure ℚ)) [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (hK_real : IsTotallyReal K)
    {p : ℕ} (hp : p.Prime) (m : ℕ)
    (hK_unr_p : IsUnramifiedAtPrime K p)
    (ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ m))))
    (σ₀ : K ≃ₐ[ℚ] K)
    (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ)) (hKL : K ≤ L)
      (hfinL : FiniteDimensional ℚ L) (_ : IsGalois ℚ L),
      let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
      let _ : NumberField K := NumberField.of_module_finite ℚ K
      let _ : NumberField L := @NumberField.of_module_finite ℚ L _ _ _ _ hfinL
      ∃ (e : Multiplicative (ZMod (p ^ m)) ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L))
        (q₁ q₂ : ℕ) (hq₁ : q₁.Prime) (hq₂ : q₂.Prime),
        q₁ ≠ q₂ ∧ q₁ ∉ B ∧ q₂ ∉ B ∧
        Module.finrank K L = p ^ m ∧
        IsTotallyReal L ∧
        (∀ (z : Multiplicative (ZMod (p ^ m))) (σ : K ≃ₐ[ℚ] K),
          (e ⟨z, σ⟩).restrictNormal K = σ) ∧
        (∀ (r : ℕ) (hr : r.Prime), r ∈ B →
          ∀ (w' : HeightOneSpectrum (𝓞 L))
            [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
            w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1) ∧
        (∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r) ∧
        (∀ (w' : HeightOneSpectrum (𝓞 L))
          [w'.asIdeal.LiesOver (ratPrimePlace q₁ hq₁).asIdeal],
          Module.finrank ((ratPrimePlace q₁ hq₁).adicCompletion ℚ) (w'.adicCompletion L) =
            p ^ m * orderOf σ₀) ∧
        (∀ (w' : HeightOneSpectrum (𝓞 L))
          [w'.asIdeal.LiesOver (ratPrimePlace q₂ hq₂).asIdeal],
          Module.finrank ((ratPrimePlace q₂ hq₂).adicCompletion ℚ) (w'.adicCompletion L) =
            p ^ m * orderOf σ₀) := by
  classical
  let _ : NumberField K := NumberField.of_module_finite ℚ K
  have _ : Fact p.Prime := ⟨hp⟩
  have hpm_pos : 1 ≤ p ^ m := one_le_pow₀ hp.pos
  have _ : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let M := Multiplicative (ZMod (p ^ m))
  let _ : MulDistribMulAction (K ≃ₐ[ℚ] K) M := mulDistribMulActionOfMulAut ψ
  let u₀ : (ZMod (p ^ m))ˣ := mulAutMultiplicativeZModEquivUnitsLocal (p ^ m) (ψ σ₀)
  have hu₀_ord : u₀ ^ orderOf σ₀ = 1 := by
    change (mulAutMultiplicativeZModEquivUnitsLocal (p ^ m) (ψ σ₀)) ^ orderOf σ₀ = 1
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  let B_places : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
    (B.subtype Nat.Prime).image fun r ↦ ratPrimePlace r.1 r.2
  obtain ⟨S, hB_sub_S, hS_gen⟩ := exists_finset_primes_generate_classGroup K B_places
  have hunr_M : ∀ r : ℕ, r.Prime → r ∣ p ^ m → IsUnramifiedAtPrime K r := by
    intro r hr hdvd
    have hr_dvd_p : r ∣ p := hr.dvd_of_dvd_pow hdvd
    have hrp : r = p := (hp.eq_one_or_self_of_dvd r hr_dvd_p).resolve_left hr.ne_one
    exact hrp ▸ hK_unr_p
  obtain ⟨q_seq, hq_prime, hq_mono, hq_not_B, hq_not_S, hq_mod, hq_unr, hq_frob⟩ :=
    exists_chebotarev_prime_seq_of_unramified K σ₀ hpm_pos hunr_M u₀ (insert 2 B) S
  let v_seq : ℕ → HeightOneSpectrum (𝓞 ℚ) := fun n ↦ ratPrimePlace (q_seq n) (hq_prime n)
  have hv_inj : Function.Injective v_seq := fun a b hab ↦ by
    have hgen := congrArg Rat.HeightOneSpectrum.natGenerator hab
    rw [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hgen
    exact hq_mono.injective hgen
  have hlocal_seq : ∀ n : ℕ,
      ∃ (w₀ : HeightOneSpectrum (𝓞 K)) (ψ_n : EquivariantLocalUnitsHom K {v_seq n} M),
        w₀.asIdeal.LiesOver (v_seq n).asIdeal ∧
        IsArithFrobAt (𝓞 ℚ) σ₀ w₀.asIdeal ∧
        ∀ (hw₀_mem : w₀ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
          (({v_seq n} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ)))),
          Function.Surjective (ψ_n.toLocalHom w₀ hw₀_mem) := fun n ↦
    exists_localUnit_step_of_chebotarev K hp m ψ σ₀ u₀ rfl hu₀_ord
      (hq_prime n) (hq_unr n) (hq_mod n) (hq_frob n)
  let w₀_fn : ℕ → HeightOneSpectrum (𝓞 K) := fun n ↦ (hlocal_seq n).choose
  let ψ_seq : ∀ n : ℕ, EquivariantLocalUnitsHom K {v_seq n} M :=
    fun n ↦ (hlocal_seq n).choose_spec.choose
  obtain ⟨i₁, j₁, i₂, j₂, Φ, hi₁j₁, hj₁i₂, hi₂j₂, hpush0, hΦ_inf, hΦ_S, hΦ_out,
    hΦ_i₁, hΦ_j₁, -, -⟩ :=
    exists_split_hom_from_localUnits_sequence hS_gen hv_inj hq_not_S ψ_seq
  let w₁ : HeightOneSpectrum (𝓞 K) := w₀_fn i₁
  let w₂ : HeightOneSpectrum (𝓞 K) := w₀_fn j₁
  have hw₀_i₁_mem : w₁ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v_seq i₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff, under_eq_iff_liesOver.mpr (hlocal_seq i₁).choose_spec.choose_spec.1]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hΦ_surj_i₁ : Function.Surjective (fun u : (w₁.adicCompletionIntegers K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁
        (adicCompletionIntegersUnitToUnit w₁ u))) :=
    surjective_of_eq_localHom Φ (ψ_seq i₁) w₁ hw₀_i₁_mem (hΦ_i₁ w₁ hw₀_i₁_mem)
      ((hlocal_seq i₁).choose_spec.choose_spec.2.2 hw₀_i₁_mem)
  have hΦ_surj : Function.Surjective Φ.toMonoidHom :=
    Function.Surjective.of_comp
      (g := fun u : (w₁.adicCompletionIntegers K)ˣ ↦
        (IdeleGroup.ofAdicCompletion (𝓞 K) K w₁ (adicCompletionIntegersUnitToUnit w₁ u) :
          IdeleClassGroup (𝓞 K) K))
      hΦ_surj_i₁
  have hw₀_j₁_mem : w₂ ∈ primesAbove (𝓞 ℚ) (𝓞 K)
      (({v_seq j₁} : Finset _) : Set (HeightOneSpectrum (𝓞 ℚ))) := by
    rw [mem_primesAbove_iff, under_eq_iff_liesOver.mpr (hlocal_seq j₁).choose_spec.choose_spec.1]
    exact Finset.mem_coe.mpr (Finset.mem_singleton_self _)
  have hΦ_surj_j₁ : Function.Surjective (fun u : (w₂.adicCompletionIntegers K)ˣ ↦
      Φ.toMonoidHom (IdeleGroup.ofAdicCompletion (𝓞 K) K w₂
        (adicCompletionIntegersUnitToUnit w₂ u))) :=
    surjective_inv_of_eq_localHom Φ (ψ_seq j₁) w₂ hw₀_j₁_mem (hΦ_j₁ w₂ hw₀_j₁_mem)
      ((hlocal_seq j₁).choose_spec.choose_spec.2.2 hw₀_j₁_mem)
  obtain ⟨L, hKL, hfinL, hgalL, habKL, e₀, hnorm, hloc_norm, -, hinf_unr, he₀_res, -⟩ :=
    exists_split_extension_of_fundamentalClassPushforward_eq_zero Φ hΦ_surj hpush0
  let _ : _root_.Algebra K L := (IntermediateField.inclusion hKL).toAlgebra
  have _ : FiniteDimensional ℚ L := hfinL
  have _ : IsGalois ℚ L := hgalL
  have _ : IsAbelianGalois K L := habKL
  let _ : NumberField L := NumberField.of_module_finite ℚ L
  have _ : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K L := Module.Free.of_divisionRing K L
  have _ : FiniteDimensional K L := FiniteDimensional.right ℚ K L
  have _ : IsScalarTower (𝓞 ℚ) (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have _ : IsScalarTower ℤ (𝓞 K) (𝓞 L) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ NumberField.RingOfIntegers.ext rfl
  have hact_eq : MulDistribMulAction.toMulAut (K ≃ₐ[ℚ] K) M = ψ :=
    toMulAut_mulDistribMulActionOfMulAut ψ
  let e : M ⋊[ψ] (K ≃ₐ[ℚ] K) ≃* (L ≃ₐ[ℚ] L) :=
    (SemidirectProduct.congr (MulEquiv.refl M) (MulEquiv.refl (K ≃ₐ[ℚ] K))
      (fun σ ↦ by rw [hact_eq]; rfl)).symm.trans e₀
  have he_res (z : M) (σ : K ≃ₐ[ℚ] K) : (e ⟨z, σ⟩).restrictNormal K = σ := he₀_res z σ
  have hcard_M : Nat.card M = p ^ m := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have hdeg_KL : Module.finrank K L = p ^ m := by
    let eProd : M ⋊[ψ] (K ≃ₐ[ℚ] K) ≃ M × (K ≃ₐ[ℚ] K) :=
      { toFun := fun g ↦ (g.left, g.right)
        invFun := fun g ↦ ⟨g.1, g.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hmul : Module.finrank ℚ K * Module.finrank K L = Module.finrank ℚ L :=
      Module.finrank_mul_finrank ℚ K L
    have hgal_eq : Module.finrank ℚ L = Module.finrank ℚ K * p ^ m := by
      rw [← IsGalois.card_aut_eq_finrank ℚ L, ← Nat.card_congr e.toEquiv,
        Nat.card_congr eProd, Nat.card_prod, hcard_M,
        IsGalois.card_aut_eq_finrank ℚ K, mul_comm]
    rw [hgal_eq] at hmul
    exact Nat.mul_left_cancel Module.finrank_pos hmul
  have hL_real : IsTotallyReal L :=
    isTotallyReal_of_isUnramifiedAtInfinitePlaces_tower hKL hK_real (hinf_unr hΦ_inf)
  have hsplit_B : ∀ (r : ℕ) (hr : r.Prime), r ∈ B →
      ∀ (w' : HeightOneSpectrum (𝓞 L)) [w'.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal],
        w'.asIdeal.ramificationIdx (𝓞 K) = 1 ∧ w'.asIdeal.inertiaDeg (𝓞 K) = 1 := by
    intro r hr hrB w' hw'_over
    let w : HeightOneSpectrum (𝓞 K) := w'.under (𝓞 K)
    have _ : w'.asIdeal.LiesOver w.asIdeal := ⟨rfl⟩
    have hw_over : w.asIdeal.LiesOver (ratPrimePlace r hr).asIdeal := ⟨by
      change (ratPrimePlace r hr).asIdeal = (w'.asIdeal.under (𝓞 K)).under (𝓞 ℚ)
      rw [Ideal.under_under]; exact hw'_over.over⟩
    have hr_B_places : ratPrimePlace r hr ∈ B_places :=
      Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_subtype.mpr hrB, rfl⟩
    have hr_S : ratPrimePlace r hr ∈ S := hB_sub_S hr_B_places
    have hw_S : w ∈ primesAbove (𝓞 ℚ) (𝓞 K) (S : Set (HeightOneSpectrum (𝓞 ℚ))) := by
      rw [mem_primesAbove_iff, under_eq_iff_liesOver.mpr hw_over]
      exact Finset.mem_coe.mpr hr_S
    obtain ⟨he1, hf1, -⟩ :=
      splitsCompletely_of_adicCompletion_units_killed hKL Φ hloc_norm habKL w
        (hΦ_S w hw_S) w'
    exact ⟨he1, hf1⟩
  have hunr_B : ∀ r ∈ B, IsUnramifiedAtPrime K r → IsUnramifiedAtPrime L r := by
    intro r hrB hKr
    rw [isUnramifiedAtPrime_iff] at hKr ⊢
    by_cases hr : r.Prime
    · intro Q hQ hQ_over
      have _ : Q.IsPrime := hQ
      have _ : Q.LiesOver (Ideal.span {(r : ℤ)}) := hQ_over
      let P : Ideal (𝓞 K) := Q.under (𝓞 K)
      have _ : Q.LiesOver P := ⟨rfl⟩
      have _ : P.IsPrime := hQ.under (𝓞 K)
      have _ : P.LiesOver (Ideal.span {(r : ℤ)}) := ⟨by
        change Ideal.span {(r : ℤ)} = (Q.under (𝓞 K)).under ℤ
        rw [Ideal.under_under]; exact hQ_over.over⟩
      have heK : P.ramificationIdx ℤ = 1 :=
        _root_.Algebra.IsUnramifiedIn.ramificationIdx_eq_one (R := ℤ) hKr ‹_›
      have _ : Q.LiesOver (ratPrimePlace r hr).asIdeal :=
        (liesOver_span_iff_liesOver_ratPrimePlace hr Q).mp hQ_over
      have hQ_ne_bot : Q ≠ ⊥ :=
        Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimePlace r hr).ne_bot Q
      let w' : HeightOneSpectrum (𝓞 L) := ⟨Q, hQ, hQ_ne_bot⟩
      have he1 : Q.ramificationIdx (𝓞 K) = 1 := (hsplit_B r hr hrB w').1
      have heQ : Q.ramificationIdx ℤ = 1 := by
        rw [Ideal.ramificationIdx_tower (R := ℤ) P Q, heK, he1, one_mul]
      exact Ideal.ramificationIdx_eq_one_iff.mp heQ
    · rcases eq_or_ne r 0 with rfl | hr0
      · simpa using _root_.Algebra.isUnramifiedIn_bot (R := ℤ) (S := 𝓞 L)
      · rcases eq_or_ne r 1 with rfl | hr1
        · intro P hP hPover
          have hover := hPover.over
          rw [show Ideal.span {((1 : ℕ) : ℤ)} = ⊤ by simp] at hover
          exact absurd hover.symm (hP.under ℤ).ne_top
        · intro P hP hPover
          have hpr : (Ideal.span {(r : ℤ)}).IsPrime := hPover.over ▸ hP.under ℤ
          have hrp : Prime (r : ℤ) :=
            (Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hr0)).mp hpr
          exact absurd (Nat.prime_iff_prime_int.mpr hrp) hr
  have hdeg_q₁ : ∀ (w' : HeightOneSpectrum (𝓞 L))
      [w'.asIdeal.LiesOver (ratPrimePlace (q_seq i₁) (hq_prime i₁)).asIdeal],
      Module.finrank ((ratPrimePlace (q_seq i₁) (hq_prime i₁)).adicCompletion ℚ)
        (w'.adicCompletion L) = p ^ m * orderOf σ₀ := fun w' ↦
    local_finrank_eq_of_surjective_local_units hKL hcard_M Φ hloc_norm habKL
      (hq_prime i₁) (hq_unr i₁) w₁ (hlocal_seq i₁).choose_spec.choose_spec.1
      (hlocal_seq i₁).choose_spec.choose_spec.2.1 hΦ_surj_i₁ w'
  have hdeg_q₂ : ∀ (w' : HeightOneSpectrum (𝓞 L))
      [w'.asIdeal.LiesOver (ratPrimePlace (q_seq j₁) (hq_prime j₁)).asIdeal],
      Module.finrank ((ratPrimePlace (q_seq j₁) (hq_prime j₁)).adicCompletion ℚ)
        (w'.adicCompletion L) = p ^ m * orderOf σ₀ := fun w' ↦
    local_finrank_eq_of_surjective_local_units hKL hcard_M Φ hloc_norm habKL
      (hq_prime j₁) (hq_unr j₁) w₂ (hlocal_seq j₁).choose_spec.choose_spec.1
      (hlocal_seq j₁).choose_spec.choose_spec.2.1 hΦ_surj_j₁ w'
  have hq_ne : q_seq i₁ ≠ q_seq j₁ := hq_mono.injective.ne hi₁j₁.ne
  have hq₁_notB : q_seq i₁ ∉ B := fun h ↦ hq_not_B i₁ (Finset.mem_insert_of_mem h)
  have hq₂_notB : q_seq j₁ ∉ B := fun h ↦ hq_not_B j₁ (Finset.mem_insert_of_mem h)
  exact ⟨L, hKL, hfinL, hgalL, e, q_seq i₁, q_seq j₁, hq_prime i₁, hq_prime j₁,
    hq_ne, hq₁_notB, hq₂_notB, hdeg_KL, hL_real, he_res, hsplit_B, hunr_B,
    hdeg_q₁, hdeg_q₂⟩

end SplitCyclicBase

section MetacyclicPGroup

/-- **Global realization of any finite metacyclic $p$-group over $\mathbb{Q}$**:
for any prime `p`, any finite metacyclic `p`-group `P`, and any finite set `B : Finset ℕ` of
rational primes, there exists a finite totally real Galois extension `L / ℚ` inside
`SeparableClosure ℚ` with `(L ≃ₐ[ℚ] L) ≃* P`, unramified at all `r ∈ B`, and satisfying
`HasDoubleSylowPlaces L`. -/
theorem exists_metacyclic_pGroup_realization
    {p : ℕ} (hp : p.Prime) (P : Type*) [Group P] [Finite P]
    (hP : IsPGroup p P) [Group.IsMetacyclic P] (B : Finset ℕ) :
    ∃ (L : IntermediateField ℚ (SeparableClosure ℚ))
      (_ : FiniteDimensional ℚ L) (_ : IsGalois ℚ L)
      (_ : P ≃* (L ≃ₐ[ℚ] L)),
      HasDoubleSylowPlaces L ∧
      IsTotallyReal L ∧
      ∀ r ∈ B, IsUnramifiedAtPrime L r := by
  classical
  obtain ⟨m, n, u, hu, π, hπ_surj⟩ :=
    exists_surjective_splitMetacyclicGroup_of_isPGroup_isMetacyclic hp P hP
  obtain ⟨K, hfinK, hgalK, eK, -, hK_real, hK_unr⟩ :=
    exists_cyclic_primePow_subfield_unramified hp (m + n) (insert p B)
  have _ : FiniteDimensional ℚ K := hfinK
  have _ : IsGalois ℚ K := hgalK
  have hK_unr_p : IsUnramifiedAtPrime K p := hK_unr p (Finset.mem_insert_self p B)
  have _ : NeZero (p ^ (m + n)) := ⟨(pow_pos hp.pos (m + n)).ne'⟩
  let gen_C : Multiplicative (ZMod (p ^ (m + n))) := Multiplicative.ofAdd 1
  let σ₀ : K ≃ₐ[ℚ] K := eK gen_C
  have hord_gen : orderOf gen_C = p ^ (m + n) := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hord_σ₀ : orderOf σ₀ = p ^ (m + n) := (eK.orderOf_eq gen_C).trans hord_gen
  let ψ : (K ≃ₐ[ℚ] K) →* MulAut (Multiplicative (ZMod (p ^ m))) :=
    (SplitMetacyclicGroup.action (p ^ m) (p ^ (m + n)) u hu).comp eK.symm.toMonoidHom
  obtain ⟨E, hKE, hfinE, hgalE, eE, q₁, q₂, hq₁, hq₂, hq_ne, -, -, hdeg_KE,
    hE_real, -, -, hE_unrB, hdeg_q₁, hdeg_q₂⟩ :=
    exists_split_cyclic_primePow_over_base K hK_real hp m hK_unr_p ψ σ₀ B
  have _ : FiniteDimensional ℚ E := hfinE
  have _ : IsGalois ℚ E := hgalE
  let _ : _root_.Algebra K E := (IntermediateField.inclusion hKE).toAlgebra
  have _ : IsScalarTower ℚ K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : Module.Free ℚ K := Module.Free.of_divisionRing ℚ K
  have _ : Module.Free K E := Module.Free.of_divisionRing K E
  let eSplit : SplitMetacyclicGroup (p ^ m) (p ^ (m + n)) u hu ≃* (E ≃ₐ[ℚ] E) :=
    (SemidirectProduct.congr (MulEquiv.refl _) eK (fun c ↦ by
      ext x; simp [ψ])).trans eE
  have hfin_E : Module.finrank ℚ E = p ^ (2 * m + n) := by
    rw [← @Module.finrank_mul_finrank ℚ K E _ _ _ _ _ _ _ _ _, hdeg_KE,
      ← IsGalois.card_aut_eq_finrank ℚ K, ← Nat.card_congr eK.toEquiv,
      Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, ← pow_add]
    ring_nf
  have hdouble_E : HasDoubleSylowPlaces E := by
    rw [hasDoubleSylowPlaces_iff]
    intro r hr hr_dvd
    rw [hfin_E] at hr_dvd
    have hr_eq : r = p := (hp.eq_one_or_self_of_dvd r (hr.dvd_of_dvd_pow hr_dvd)).resolve_left
      hr.ne_one
    subst hr_eq
    rw [hasDoubleSylowPlace_iff]
    let _ : NumberField E := NumberField.of_module_finite ℚ E
    have hfac : (Module.finrank ℚ E).factorization r = 2 * m + n := by
      rw [hfin_E, hr.factorization_pow, Finsupp.single_eq_same]
    refine ⟨ratPrimePlace q₁ hq₁, ratPrimePlace q₂ hq₂,
      fun h ↦ hq_ne (by
        have hg := congrArg Rat.HeightOneSpectrum.natGenerator h
        rwa [natGenerator_ratPrimePlace, natGenerator_ratPrimePlace] at hg),
      fun w₁ _ ↦ ?_, fun w₂ _ ↦ ?_⟩
    · rw [hfac, hdeg_q₁ w₁, hord_σ₀, ← pow_add,
        show m + (m + n) = 2 * m + n by ring]
    · rw [hfac, hdeg_q₂ w₂, hord_σ₀, ← pow_add,
        show m + (m + n) = 2 * m + n by ring]
  have hE_unrB' : ∀ r ∈ B, IsUnramifiedAtPrime E r := fun r hrB ↦
    hE_unrB r hrB (hK_unr r (Finset.mem_insert_of_mem hrB))
  obtain ⟨L, _, hfinL, hgalL, eP, -, hL_double, hL_unr, hL_real⟩ :=
    exists_subfield_of_surjective eSplit π hπ_surj
  exact ⟨L, hfinL, hgalL, eP, hL_double hdouble_E, hL_real hE_real,
    fun r hrB ↦ hL_unr r (hE_unrB' r hrB)⟩

end MetacyclicPGroup

end TauCeti.Algebra.SchacherSonnProof
