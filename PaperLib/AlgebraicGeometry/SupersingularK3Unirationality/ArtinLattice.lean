module

public import PaperLib.AlgebraicGeometry.K3Surface.Lattice
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeA.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.RootLattice.TypeD.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.TwoElementary

import TauCeti.LinearAlgebra.FiniteBilinearModule.OddCyclic.GaussSum

/-!
# $p$-Elementary Neron-Severi Lattices, Artin Invariants, and Milgram-Nikulin Arithmetic

Develops $p$-elementary integral lattices (`IsPElementary`, `pElementaryLength`) and Artin's
supersingular K3 Neron-Severi invariant $\sigma_0$ (`IsArtinSupersingularK3Lattice`), signature
$(1, 0, 21)$ Milgram-Nikulin arithmetic, odd-prime Legendre determinant and $p \equiv 3 \pmod{4}$
parity laws vs.\ `oddLengthFiveWitness` at $p = 5$, dyadic Nikulin laws at $p = 2$, and explicit
Artin supersingular K3 lattice models at $p = 2$ and $p = 4m + 3$.

## Main declarations

* `TauCeti.IntegralLattice.IsPElementary`, `TauCeti.IntegralLattice.pElementaryLength`,
  `IsPElementary.pElementaryLength_eq_finrank_zmod`,
  `IsPElementary.nonempty_discriminantGroup_addEquiv`, `IsPElementary.discriminant_eq_pow`,
  `IsPElementary.pElementaryLength_le_finrank`, `pElementaryLength_orthogonalSum`,
  `isUnimodular_iff_isPElementary_and_pElementaryLength_eq_zero`,
  `IsUnimodular.isPElementary_smul`, `IsUnimodular.pElementaryLength_smul`.
* `AlgebraicGeometry.IsArtinSupersingularK3Lattice`, `oddLengthFiveWitness`,
  `exists_oddCyclic_pi_isometry_of_signature_one_zero_twenty_one`,
  `even_pElementaryLength_of_signature_one_zero_twenty_one_of_mod_four_eq_three`,
  `prod_legendreSym_of_isArtinSupersingularK3Lattice`,
  `discriminantQuadratic_add_self_and_isometry_dyadicV_of_length_two`,
  `pElementaryLength_two_le_twenty_of_quadratic_add_self_eq_zero`, `negativeD₄Lattice`,
  `artinTwoSigmaOneLattice`, `artinTwoSigmaTwoLattice`, `binary3Mod4Matrix`, `binary3Mod4Lattice`,
  `artin3Mod4SigmaOneLattice`, `artin3Mod4SigmaTwoLattice`,
  `not_isArtinSupersingularK3Lattice_k3Lattice`.
-/

@[expose] public section

open Module TauCeti TauCeti.FiniteQuadraticModule

namespace TauCeti.IntegralLattice

/-! ### $p$-Elementary integral lattices and $p$-elementary length -/

section PElementary
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
private theorem zmod_elementary_module_aux (p : ℕ) [Fact p.Prime] (G : Type*)
    [AddCommGroup G] [Finite G] [Module (ZMod p) G] :
    ∃ a : ℕ, Nonempty (G ≃+ (Fin a → ZMod p)) ∧ Nat.card G = p ^ a := by
  have _ : Module.Finite (ZMod p) G := Module.Finite.of_finite
  exact ⟨Module.finrank (ZMod p) G, ⟨(Module.finBasis (ZMod p) G).equivFun.toAddEquiv⟩,
    by simpa only [Nat.card_zmod] using Module.natCard_eq_pow_finrank (K := ZMod p) (V := G)⟩

private theorem zmod_elementary_structure {p : ℕ} [Fact p.Prime] {G : Type*}
    [AddCommGroup G] [Finite G] (hG : ∀ x : G, p • x = 0) :
    ∃ a : ℕ, Nonempty (G ≃+ (Fin a → ZMod p)) ∧ Nat.card G = p ^ a :=
  let _ : Module (ZMod p) G := AddCommGroup.zmodModule hG
  zmod_elementary_module_aux p G

/-- `L` is **$p$-elementary** if `L.form` is nondegenerate and `p` kills $A_L = L^\vee / L$. -/
def IsPElementary (p : ℕ) (L : IntegralLattice V) : Prop :=
  L.form.Nondegenerate ∧ ∀ x : L.DiscriminantGroup, p • x = 0

/-- Unfolding equality for `IsPElementary p L`. -/
theorem isPElementary_def (p : ℕ) (L : IntegralLattice V) :
    L.IsPElementary p = (L.form.Nondegenerate ∧ ∀ x : L.DiscriminantGroup, p • x = 0) := rfl

/-- `L` is $p$-elementary iff `L.form` is nondegenerate and `p` kills `L.DiscriminantGroup`. -/
@[grind =] theorem isPElementary_iff (p : ℕ) (L : IntegralLattice V) :
    L.IsPElementary p ↔ L.form.Nondegenerate ∧ ∀ x : L.DiscriminantGroup, p • x = 0 := Iff.rfl

/-- Every $p$-elementary integral lattice is nondegenerate. -/
theorem IsPElementary.isNondegenerate {p : ℕ} {L : IntegralLattice V} (hL : L.IsPElementary p) :
    L.IsNondegenerate := ⟨hL.1⟩

/-- The **$p$-elementary length** $\ell_p(L) := \lfloor \log_p \mathrm{disc}(L) \rfloor$
($\dim_{\mathbb{F}_p}(A_L)$ when `p` is prime and `L` is $p$-elementary). -/
noncomputable def pElementaryLength (p : ℕ) (L : IntegralLattice V) : ℕ := Nat.log p L.discriminant

/-- Unfolding equality for `pElementaryLength p L`. -/
theorem pElementaryLength_def (p : ℕ) (L : IntegralLattice V) :
    L.pElementaryLength p = Nat.log p L.discriminant := rfl

/-- For prime `p`, `L.discriminant = p ^ a` implies `L.pElementaryLength p = a`. -/
theorem pElementaryLength_of_discriminant_eq_pow {p a : ℕ} [hp : Fact p.Prime]
    {L : IntegralLattice V} (hdisc : L.discriminant = p ^ a) :
    L.pElementaryLength p = a := by rw [pElementaryLength_def, hdisc, Nat.log_pow hp.out.one_lt]

/-- For prime `p` and $p$-elementary `L`, $\ell_p(L) = \dim_{\mathbb{Z}/p\mathbb{Z}}(A_L)$ for any
`ZMod p`-module structure on $A_L$ (in particular `AddCommGroup.zmodModule hL.2`). -/
theorem IsPElementary.pElementaryLength_eq_finrank_zmod {p : ℕ} [Fact p.Prime]
    {L : IntegralLattice V} (hL : L.IsPElementary p) [Module (ZMod p) L.DiscriminantGroup] :
    L.pElementaryLength p = Module.finrank (ZMod p) L.DiscriminantGroup := by
  let _ : L.IsNondegenerate := hL.isNondegenerate
  have _ : Module.Finite (ZMod p) L.DiscriminantGroup := Module.Finite.of_finite
  refine L.pElementaryLength_of_discriminant_eq_pow (L.natCard_discriminantGroup.symm.trans ?_)
  simpa only [Nat.card_zmod] using
    Module.natCard_eq_pow_finrank (K := ZMod p) (V := L.DiscriminantGroup)

/-- Lattice isometries preserve and reflect $p$-elementarity. -/
theorem Isometry.isPElementary_iff {p : ℕ} {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : L.IsPElementary p ↔ M.IsPElementary p := by
  rw [IntegralLattice.isPElementary_iff, IntegralLattice.isPElementary_iff,
    e.form_nondegenerate_iff]
  refine and_congr_right fun _ ↦ ⟨fun h y ↦ ?_, fun h x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := e.discriminantGroupEquiv.surjective y; rw [← map_nsmul, h x, map_zero]
  · exact e.discriminantGroupEquiv.injective (by rw [map_nsmul, h _, map_zero])

/-- Lattice isometries preserve $p$-elementary length. -/
theorem Isometry.pElementaryLength_eq {p : ℕ} {L : IntegralLattice V} {M : IntegralLattice W}
    (e : Isometry L M) : L.pElementaryLength p = M.pElementaryLength p := by
  rw [pElementaryLength_def, pElementaryLength_def, e.discriminant_eq]

private theorem exists_discriminantGroup_addEquiv_and_card_aux {p : ℕ} [Fact p.Prime]
    {L : IntegralLattice V} (hL : L.IsPElementary p) :
    Nonempty (L.DiscriminantGroup ≃+ (Fin (L.pElementaryLength p) → ZMod p)) ∧
      Nat.card L.DiscriminantGroup = p ^ L.pElementaryLength p ∧
      L.discriminant = p ^ L.pElementaryLength p := by
  let _ : L.IsNondegenerate := hL.isNondegenerate
  obtain ⟨a, ⟨e⟩, hcard⟩ := zmod_elementary_structure hL.2
  have hdisc : L.discriminant = p ^ a := L.natCard_discriminantGroup.symm.trans hcard
  rw [L.pElementaryLength_of_discriminant_eq_pow hdisc]; exact ⟨⟨e⟩, hcard, hdisc⟩

/-- For prime `p` and $p$-elementary `L`, $A_L \simeq_+ (\mathbb{Z}/p\mathbb{Z})^{\ell_p(L)}$. -/
theorem IsPElementary.nonempty_discriminantGroup_addEquiv {p : ℕ} [Fact p.Prime]
    {L : IntegralLattice V} (hL : L.IsPElementary p) :
    Nonempty (L.DiscriminantGroup ≃+ (Fin (L.pElementaryLength p) → ZMod p)) :=
  (exists_discriminantGroup_addEquiv_and_card_aux hL).1

/-- For a prime `p` and a $p$-elementary lattice `L`, $|A_L| = p^{\ell_p(L)}$. -/
theorem IsPElementary.natCard_discriminantGroup {p : ℕ} [Fact p.Prime] {L : IntegralLattice V}
    (hL : L.IsPElementary p) : Nat.card L.DiscriminantGroup = p ^ L.pElementaryLength p :=
  (exists_discriminantGroup_addEquiv_and_card_aux hL).2.1

/-- For a prime `p` and a $p$-elementary lattice `L`, $\mathrm{disc}(L) = p^{\ell_p(L)}$. -/
theorem IsPElementary.discriminant_eq_pow {p : ℕ} [Fact p.Prime] {L : IntegralLattice V}
    (hL : L.IsPElementary p) : L.discriminant = p ^ L.pElementaryLength p :=
  (exists_discriminantGroup_addEquiv_and_card_aux hL).2.2

/-- Any integral lattice of prime discriminant `p` is $p$-elementary of length `1`. -/
theorem isPElementary_of_discriminant_eq_prime {p : ℕ} [hp : Fact p.Prime] {L : IntegralLattice V}
    (hdisc : L.discriminant = p) : L.IsPElementary p ∧ L.pElementaryLength p = 1 := by
  have hnd : L.form.Nondegenerate := L.discriminant_pos_iff.mp (hdisc ▸ hp.out.pos)
  have hcard : Nat.card L.DiscriminantGroup = p := L.natCard_discriminantGroup.trans hdisc
  exact ⟨⟨hnd, fun _ ↦ hcard ▸ card_nsmul_eq_zero'⟩,
    L.pElementaryLength_of_discriminant_eq_pow (by simpa only [pow_one] using hdisc)⟩

/-- For a prime `p` and $p$-elementary `L`, $\ell_p(L) \le \mathrm{rank}_{\mathbb{Z}}(L)$. -/
theorem IsPElementary.pElementaryLength_le_finrank {p : ℕ} [hp : Fact p.Prime]
    {L : IntegralLattice V} (hL : L.IsPElementary p) :
    L.pElementaryLength p ≤ Module.finrank ℤ L := by
  let _ : L.IsNondegenerate := hL.isNondegenerate
  have hdvd := L.natCard_discriminantGroup_dvd_pow_finrank p hL.2
  rw [hL.natCard_discriminantGroup, ← L.finrank_carrier] at hdvd
  exact (Nat.pow_dvd_pow_iff_le_right hp.out.one_lt).mp hdvd

/-- Orthogonal direct sum of lattices is $p$-elementary iff both summands are $p$-elementary. -/
@[grind =] theorem isPElementary_orthogonalSum_iff (p : ℕ) (L : IntegralLattice V)
    (M : IntegralLattice W) :
    (L.orthogonalSum M).IsPElementary p ↔ L.IsPElementary p ∧ M.IsPElementary p := by
  let e := L.discriminantGroupOrthogonalSumEquiv M
  have hnsmul (z : (L.orthogonalSum M).DiscriminantGroup) : e (p • z) = p • e z := by
    rw [← Nat.cast_smul_eq_nsmul ℤ, ← Nat.cast_smul_eq_nsmul ℤ, e.map_smul]
  rw [isPElementary_iff, isPElementary_iff, isPElementary_iff, nondegenerate_orthogonalSum_iff]
  refine ⟨fun ⟨⟨hndL, hndM⟩, hkill⟩ ↦ ⟨⟨hndL, fun x ↦ ?_⟩, ⟨hndM, fun y ↦ ?_⟩⟩,
    fun ⟨⟨hndL, hL⟩, ⟨hndM, hM⟩⟩ ↦ ⟨⟨hndL, hndM⟩, fun z ↦ ?_⟩⟩
  · have h := congrArg e (hkill (e.symm (x, 0)))
    rw [hnsmul, e.map_eq_zero_iff.mpr rfl, e.apply_symm_apply] at h; exact congrArg Prod.fst h
  · have h := congrArg e (hkill (e.symm (0, y)))
    rw [hnsmul, e.map_eq_zero_iff.mpr rfl, e.apply_symm_apply] at h; exact congrArg Prod.snd h
  · exact e.map_eq_zero_iff.mp (by rw [hnsmul]; exact Prod.ext (hL _) (hM _))

/-- The orthogonal direct sum of two $p$-elementary lattices is $p$-elementary. -/
theorem IsPElementary.orthogonalSum {p : ℕ} {L : IntegralLattice V} {M : IntegralLattice W}
    (hL : L.IsPElementary p) (hM : M.IsPElementary p) :
    (L.orthogonalSum M).IsPElementary p := (L.isPElementary_orthogonalSum_iff p M).mpr ⟨hL, hM⟩

/-- For prime `p` and $p$-elementary `L, M`, $\ell_p(L \oplus M) = \ell_p(L) + \ell_p(M)$. -/
theorem pElementaryLength_orthogonalSum {p : ℕ} [Fact p.Prime] {L : IntegralLattice V}
    {M : IntegralLattice W} (hL : L.IsPElementary p) (hM : M.IsPElementary p) :
    (L.orthogonalSum M).pElementaryLength p = L.pElementaryLength p + M.pElementaryLength p :=
  (L.orthogonalSum M).pElementaryLength_of_discriminant_eq_pow
    (by rw [discriminant_orthogonalSum, hL.discriminant_eq_pow, hM.discriminant_eq_pow, pow_add])

/-- Form negation preserves and reflects $p$-elementarity. -/
@[grind =] theorem isPElementary_neg_iff (p : ℕ) (L : IntegralLattice V) :
    (-L).IsPElementary p ↔ L.IsPElementary p := by
  rw [isPElementary_iff, isPElementary_iff, nondegenerate_neg_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h y ↦ ?_⟩
  · have hx := congrArg L.discriminantGroupNegEquiv (h (L.discriminantGroupNegEquiv.symm x))
    rwa [map_nsmul, map_zero, LinearEquiv.apply_symm_apply] at hx
  · exact L.discriminantGroupNegEquiv.injective (by rw [map_nsmul, map_zero]; exact h _)

/-- Form negation preserves $p$-elementarity. -/
theorem IsPElementary.neg {p : ℕ} {L : IntegralLattice V} (hL : L.IsPElementary p) :
    (-L).IsPElementary p := (L.isPElementary_neg_iff p).mpr hL

/-- Form negation preserves $p$-elementary length. -/
@[simp, grind =] theorem pElementaryLength_neg (p : ℕ) (L : IntegralLattice V) :
    (-L).pElementaryLength p = L.pElementaryLength p := by
  rw [pElementaryLength_def, pElementaryLength_def, discriminant_neg]

/-- Every unimodular integral lattice is $p$-elementary for every `p : ℕ`. -/
theorem IsUnimodular.isPElementary (p : ℕ) {L : IntegralLattice V} (hU : L.IsUnimodular) :
    L.IsPElementary p :=
  have _ : Subsingleton L.DiscriminantGroup :=
    L.isUnimodular_iff_subsingleton_discriminantGroup.mp hU
  ⟨hU.nondegenerate, fun _ ↦ Subsingleton.elim _ _⟩

/-- Every unimodular integral lattice has $p$-elementary length `0` for every `p : ℕ`. -/
theorem IsUnimodular.pElementaryLength_eq_zero (p : ℕ) {L : IntegralLattice V}
    (hU : L.IsUnimodular) : L.pElementaryLength p = 0 := by
  rw [pElementaryLength_def, L.isUnimodular_iff_discriminant_eq_one.mp hU, Nat.log_one_right]

/-- For prime `p`, `L` is unimodular iff `L` is $p$-elementary of length `0`. -/
theorem isUnimodular_iff_isPElementary_and_pElementaryLength_eq_zero {p : ℕ} [Fact p.Prime]
    (L : IntegralLattice V) : L.IsUnimodular ↔ L.IsPElementary p ∧ L.pElementaryLength p = 0 := by
  refine ⟨fun hU ↦ ⟨hU.isPElementary p, hU.pElementaryLength_eq_zero p⟩, fun ⟨hL, h0⟩ ↦ ?_⟩
  rw [L.isUnimodular_iff_discriminant_eq_one, hL.discriminant_eq_pow, h0, pow_zero]

/-- Scaling a unimodular lattice `U₀` by a prime `p` gives a $p$-elementary lattice. -/
theorem IsUnimodular.isPElementary_smul (p : ℕ) [hp : Fact p.Prime] {U₀ : IntegralLattice V}
    (hU : U₀.IsUnimodular) : ((p : ℤ) • U₀).IsPElementary p := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  refine ⟨(nondegenerate_smul_iff hp0 U₀).mpr hU.nondegenerate, fun x ↦ ?_⟩
  induction x using Submodule.Quotient.induction_on with
  | _ y =>
    rw [← Submodule.Quotient.mk_smul, discriminantGroup_mk_eq_zero_iff,
      Submodule.coe_smul_of_tower, smul_carrier]
    refine U₀.isUnimodular_iff_dualCarrier_le.mp hU ?_
    rw [dualCarrier, LinearMap.BilinForm.mem_dualSubmodule]; intro z hz
    have hy := (LinearMap.BilinForm.mem_dualSubmodule _).mp y.2 z hz
    rw [smul_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul] at hy
    rw [← Nat.cast_smul_eq_nsmul ℚ, map_smul, LinearMap.smul_apply, smul_eq_mul]; exact hy

/-- For unimodular `U₀` and prime `p`, $\ell_p(p \cdot U_0) = \mathrm{rank}_{\mathbb{Z}}(U_0)$. -/
theorem IsUnimodular.pElementaryLength_smul (p : ℕ) [Fact p.Prime] {U₀ : IntegralLattice V}
    (hU : U₀.IsUnimodular) : ((p : ℤ) • U₀).pElementaryLength p = Module.finrank ℤ U₀ :=
  ((p : ℤ) • U₀).pElementaryLength_of_discriminant_eq_pow
    (by rw [discriminant_smul, U₀.isUnimodular_iff_discriminant_eq_one.mp hU, mul_one,
      Int.natAbs_natCast])
end PElementary
end TauCeti.IntegralLattice

namespace AlgebraicGeometry

open TauCeti.IntegralLattice

/-! ### Artin supersingular K3 lattices and signature-$(1, 0, 21)$ invariants -/

section ArtinDefinition
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
/-- `L` is an **Artin supersingular K3 lattice** at `(p, σ₀)` if `L` is even, $p$-elementary, of
signature `(1, 0, 21)`, with `1 ≤ σ₀ ≤ 10` and $\mathrm{disc}(L) = p^{2\sigma_0}$. -/
def IsArtinSupersingularK3Lattice (p σ₀ : ℕ) (L : IntegralLattice V) : Prop :=
  L.IsEven ∧ L.IsPElementary p ∧ L.signature = (1, 0, 21) ∧
    1 ≤ σ₀ ∧ σ₀ ≤ 10 ∧ L.discriminant = p ^ (2 * σ₀)

/-- Unfolding equality for `IsArtinSupersingularK3Lattice p σ₀ L`. -/
theorem isArtinSupersingularK3Lattice_def (p σ₀ : ℕ) (L : IntegralLattice V) :
    IsArtinSupersingularK3Lattice p σ₀ L = (L.IsEven ∧ L.IsPElementary p ∧
      L.signature = (1, 0, 21) ∧ 1 ≤ σ₀ ∧ σ₀ ≤ 10 ∧ L.discriminant = p ^ (2 * σ₀)) := rfl

/-- Equivalence unfolding `IsArtinSupersingularK3Lattice p σ₀ L` into evenness, $p$-elementarity,
signature `(1, 0, 21)`, `1 ≤ σ₀ ≤ 10`, and `L.discriminant = p ^ (2 * σ₀)`. -/
@[grind =] theorem isArtinSupersingularK3Lattice_iff (p σ₀ : ℕ) (L : IntegralLattice V) :
    IsArtinSupersingularK3Lattice p σ₀ L ↔ L.IsEven ∧ L.IsPElementary p ∧
      L.signature = (1, 0, 21) ∧ 1 ≤ σ₀ ∧ σ₀ ≤ 10 ∧ L.discriminant = p ^ (2 * σ₀) := Iff.rfl

/-- Every Artin supersingular K3 lattice is even. -/
theorem IsArtinSupersingularK3Lattice.isEven {p σ₀ : ℕ} {L : IntegralLattice V}
    (h : IsArtinSupersingularK3Lattice p σ₀ L) : L.IsEven := h.1

/-- Every Artin supersingular K3 lattice at `(p, σ₀)` is $p$-elementary. -/
theorem IsArtinSupersingularK3Lattice.isPElementary {p σ₀ : ℕ} {L : IntegralLattice V}
    (h : IsArtinSupersingularK3Lattice p σ₀ L) : L.IsPElementary p := h.2.1

/-- Every Artin supersingular K3 lattice is nondegenerate. -/
theorem IsArtinSupersingularK3Lattice.isNondegenerate {p σ₀ : ℕ} {L : IntegralLattice V}
    (h : IsArtinSupersingularK3Lattice p σ₀ L) : L.IsNondegenerate := h.2.1.isNondegenerate

/-- Every Artin supersingular K3 lattice has signature `(1, 0, 21)`. -/
theorem IsArtinSupersingularK3Lattice.signature_eq {p σ₀ : ℕ} {L : IntegralLattice V}
    (h : IsArtinSupersingularK3Lattice p σ₀ L) : L.signature = (1, 0, 21) := h.2.2.1

/-- For prime `p`, an Artin supersingular K3 lattice at `(p, σ₀)` has $\ell_p(L) = 2\sigma_0$. -/
theorem IsArtinSupersingularK3Lattice.pElementaryLength_eq {p σ₀ : ℕ} [Fact p.Prime]
    {L : IntegralLattice V} (h : IsArtinSupersingularK3Lattice p σ₀ L) :
    L.pElementaryLength p = 2 * σ₀ := L.pElementaryLength_of_discriminant_eq_pow h.2.2.2.2.2

/-- Length characterization of `IsArtinSupersingularK3Lattice p σ₀ L` for prime `p`. -/
theorem isArtinSupersingularK3Lattice_iff_pElementaryLength {p σ₀ : ℕ} [Fact p.Prime]
    (L : IntegralLattice V) : IsArtinSupersingularK3Lattice p σ₀ L ↔ L.IsEven ∧ L.IsPElementary p ∧
      L.signature = (1, 0, 21) ∧ 1 ≤ σ₀ ∧ σ₀ ≤ 10 ∧ L.pElementaryLength p = 2 * σ₀ := by
  rw [isArtinSupersingularK3Lattice_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun hP ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦
      ⟨L.pElementaryLength_of_discriminant_eq_pow, fun hlen ↦ hlen ▸ hP.discriminant_eq_pow⟩

/-- Lattice isometries preserve and reflect `IsArtinSupersingularK3Lattice p σ₀`. -/
theorem isArtinSupersingularK3Lattice_iff_of_isometry {p σ₀ : ℕ} {L : IntegralLattice V}
    {M : IntegralLattice W} (e : IntegralLattice.Isometry L M) :
    IsArtinSupersingularK3Lattice p σ₀ L ↔ IsArtinSupersingularK3Lattice p σ₀ M := by
  rw [isArtinSupersingularK3Lattice_iff, isArtinSupersingularK3Lattice_iff, e.isEven_iff,
    e.isPElementary_iff, e.signature_eq, e.discriminant_eq]
end ArtinDefinition

section SignatureOneZeroTwentyOne
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
private theorem sig_components_of_one_zero_twenty_one {L : IntegralLattice V}
    (hsig : L.signature = (1, 0, 21)) : L.sigPos = 1 ∧ L.sigNull = 0 ∧ L.sigNeg = 21 := by
  simpa only [signature, Prod.mk.injEq] using hsig

/-- Every integral lattice of signature `(1, 0, 21)` has `ℤ`-rank `22`. -/
theorem finrank_eq_twenty_two_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hsig : L.signature = (1, 0, 21)) : Module.finrank ℤ L = 22 := by
  obtain ⟨h1, h0, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  rw [L.finrank_carrier, ← L.signature_sum_eq_finrank, h1, h0, h21]

/-- Every integral lattice of signature `(1, 0, 21)` is indefinite. -/
theorem isIndefinite_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hsig : L.signature = (1, 0, 21)) : L.IsIndefinite := by
  obtain ⟨h1, -, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  have hpos : 0 < L.sigPos := by rw [h1]; decide
  have hneg : 0 < L.sigNeg := by rw [h21]; decide
  exact L.isIndefinite_iff_not_semidef.mpr
    ⟨fun hp ↦ hneg.ne' (L.isPosSemidef_iff_sigNeg_eq_zero.mp hp),
      fun hn ↦ hpos.ne' (L.isNegSemidef_iff_sigPos_eq_zero.mp hn)⟩

/-- Every integral lattice of signature `(1, 0, 21)` has a nondegenerate bilinear form. -/
theorem nondegenerate_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hsig : L.signature = (1, 0, 21)) : L.form.Nondegenerate := by
  by_contra hdeg
  have hpos : 0 < L.sigNull :=
    L.isDegenerate_iff_sigNull_pos.mp (L.isDegenerate_iff_not_nondegenerate.mpr hdeg)
  have h0 := (sig_components_of_one_zero_twenty_one hsig).2.1; omega

/-- Every integral lattice of signature `(1, 0, 21)` satisfies $\det(L) = -\mathrm{disc}(L)$. -/
theorem determinant_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hsig : L.signature = (1, 0, 21)) : L.determinant = -(L.discriminant : ℤ) := by
  rw [L.determinant_eq_neg_one_pow_sigNeg_mul_discriminant,
    (sig_components_of_one_zero_twenty_one hsig).2.2]; norm_num

/-- **Milgram's Gauss-sum identity for signature `(1, 0, 21)`**: for any even nondegenerate
integral lattice `L` of signature `(1, 0, 21)`, $\mathrm{sign}(q_L) = 4$ in `ZMod 8`. -/
theorem gaussSign_discriminantQuadraticModule_of_signature_one_zero_twenty_one
    {L : IntegralLattice V} [L.IsNondegenerate] (hEven : L.IsEven)
    (hsig : L.signature = (1, 0, 21)) :
    (L.discriminantQuadraticModule hEven).gaussSign = 4 := by
  obtain ⟨h1, -, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  rw [L.gaussSign_discriminantQuadraticModule_eq_sigPos_sub_sigNeg hEven, h1, h21]; decide

/-- The discriminant quadratic module $q_L$ of an even nondegenerate lattice `L` of signature
`(1, 0, 21)` is never metabolic (admits no quadratic Lagrangian subgroup). -/
theorem not_isMetabolic_discriminantQuadraticModule_of_signature_one_zero_twenty_one
    {L : IntegralLattice V} [L.IsNondegenerate] (hEven : L.IsEven)
    (hsig : L.signature = (1, 0, 21)) :
    ¬ (L.discriminantQuadraticModule hEven).IsMetabolic := fun hmet ↦ by
  have h0 := gaussSign_eq_zero_of_isMetabolic hmet
  rw [gaussSign_discriminantQuadraticModule_of_signature_one_zero_twenty_one hEven hsig] at h0
  revert h0; decide

/-- An even integral lattice of signature `(1, 0, 21)` is never unimodular. -/
theorem not_isUnimodular_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hEven : L.IsEven) (hsig : L.signature = (1, 0, 21)) : ¬ L.IsUnimodular := fun hU ↦ by
  obtain ⟨h1, -, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  have hdiv := L.eight_dvd_sigPos_sub_sigNeg_of_isUnimodular hEven hU; rw [h1, h21] at hdiv; omega

/-- Every even integral lattice of signature `(1, 0, 21)` satisfies `1 < L.discriminant`. -/
theorem one_lt_discriminant_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hEven : L.IsEven) (hsig : L.signature = (1, 0, 21)) : 1 < L.discriminant := by
  have hpos := L.discriminant_pos_iff.mpr (nondegenerate_of_signature_one_zero_twenty_one hsig)
  have hne1 : L.discriminant ≠ 1 := fun h1 ↦
    not_isUnimodular_of_signature_one_zero_twenty_one hEven hsig
      (L.isUnimodular_iff_discriminant_eq_one.mpr h1)
  omega

/-- Any even $p$-elementary lattice `L` of signature `(1, 0, 21)` at a prime `p` has length
`1 ≤ L.pElementaryLength p ≤ 22`. -/
theorem one_le_and_pElementaryLength_le_twenty_two_of_signature_one_zero_twenty_one {p : ℕ}
    [Fact p.Prime] {L : IntegralLattice V} (hEven : L.IsEven) (hP : L.IsPElementary p)
    (hsig : L.signature = (1, 0, 21)) :
    1 ≤ L.pElementaryLength p ∧ L.pElementaryLength p ≤ 22 := by
  refine ⟨?_, ?_⟩
  · by_contra hlt
    exact not_isUnimodular_of_signature_one_zero_twenty_one hEven hsig
      (L.isUnimodular_iff_isPElementary_and_pElementaryLength_eq_zero.mpr ⟨hP, by omega⟩)
  · simpa only [finrank_eq_twenty_two_of_signature_one_zero_twenty_one hsig] using
      hP.pElementaryLength_le_finrank
end SignatureOneZeroTwentyOne

/-! ### Odd-prime Milgram-Legendre arithmetic and parity dichotomy -/

section OddPrimeMilgramLegendre
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
private theorem exists_isometry_pi_oddCyclic_of_prime_torsion {p : ℕ} [hp : Fact p.Prime]
    (hodd : Odd p) (A : FiniteQuadraticModule) (hA : A.IsNondegenerate) (hpA : ∀ x : A, p • x = 0)
    {a : ℕ} (hcard : Nat.card A = p ^ a) :
    ∃ θ : Fin a → ℤ, (∀ i, IsCoprime (p : ℤ) (θ i)) ∧
      Nonempty (FiniteQuadraticModule.Isometry (pi fun i : Fin a ↦ oddCyclic p hodd (θ i)) A) := by
  obtain ⟨n, m, hm, θ, hmθ, ⟨f⟩⟩ := exists_isometry_pi_oddCyclic A hA (hcard ▸ hodd.pow)
  have hmi (i : Fin n) : m i = p := by
    classical
    have hkill (y : oddCyclic (m i) (hm i) (θ i)) : p • y = 0 := by
      have hy : p • (Pi.single i y : pi fun j ↦ oddCyclic (m j) (hm j) (θ j)) = 0 :=
        f.toLinearEquiv.injective (by rw [map_nsmul, map_zero]; exact hpA _)
      simpa only [Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply] using congrFun hy i
    have h1 : p • (1 : ZMod (m i)) = 0 := hkill (1 : ZMod (m i))
    exact (hp.out.eq_one_or_self_of_dvd (m i)
      (ZMod.addOrderOf_one (m i) ▸ addOrderOf_dvd_of_nsmul_eq_zero h1)).resolve_left
      (hmθ i).1.ne_one
  have hc := Nat.card_congr f.toLinearEquiv.toEquiv
  rw [hcard, Nat.card_pi] at hc
  obtain rfl : n = a := Nat.pow_right_injective hp.out.two_le (by simpa [hmi] using hc)
  obtain rfl : m = fun _ ↦ p := funext hmi
  exact ⟨θ, fun i ↦ (hmθ i).2, ⟨f⟩⟩

/-- **Exact Milgram-Legendre congruence modulo `8`** for any odd-prime cyclic decomposition of the
discriminant quadratic module of an even signature-`(1, 0, 21)` lattice. -/
theorem milgram_legendre_congruence_of_oddCyclic_isometry {p a : ℕ} [Fact p.Prime] (hodd : Odd p)
    {L : IntegralLattice V} [L.IsNondegenerate] (hEven : L.IsEven)
    (hsig : L.signature = (1, 0, 21)) {θ : Fin a → ℤ} (hθ : ∀ i, IsCoprime (p : ℤ) (θ i))
    (f : FiniteQuadraticModule.Isometry
      (pi fun i : Fin a ↦ oddCyclic p hodd (θ i)) (L.discriminantQuadraticModule hEven)) :
    (a : ZMod 8) * (1 - p) + 2 * ∑ i : Fin a, (1 - (legendreSym p (θ i) : ZMod 8)) = 4 := by
  have hgs := f.gaussSign_eq
  rw [gaussSign_discriminantQuadraticModule_of_signature_one_zero_twenty_one hEven hsig,
    gaussSign_pi _ fun i ↦ (isNondegenerate_oddCyclic_iff p hodd (θ i)).mpr (hθ i)] at hgs
  have hterm (i : Fin a) : (oddCyclic p hodd (θ i)).gaussSign =
      (1 - (p : ZMod 8)) + 2 * (1 - (legendreSym p (θ i) : ZMod 8)) := by
    have h1 := gaussSign_oddCyclic hodd 1 (hθ i)
    rw [show oddCyclic (p ^ 1) hodd.pow (θ i) = oddCyclic p hodd (θ i) by congr 1; exact pow_one p]
      at h1; rw [h1]; push_cast; ring
  rwa [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at hgs

/-- **Odd-prime Nikulin cyclic decomposition and Milgram-Legendre congruence** for an even
$p$-elementary lattice `L` of signature `(1, 0, 21)`. -/
theorem exists_oddCyclic_pi_isometry_of_signature_one_zero_twenty_one {p : ℕ} [Fact p.Prime]
    (hodd : Odd p) {L : IntegralLattice V} [L.IsNondegenerate] (hEven : L.IsEven)
    (hP : L.IsPElementary p) (hsig : L.signature = (1, 0, 21)) :
    ∃ θ : Fin (L.pElementaryLength p) → ℤ, (∀ i, IsCoprime (p : ℤ) (θ i)) ∧
      Nonempty (FiniteQuadraticModule.Isometry
        (pi fun i : Fin (L.pElementaryLength p) ↦ oddCyclic p hodd (θ i))
        (L.discriminantQuadraticModule hEven)) ∧
      ((L.pElementaryLength p : ZMod 8) * (1 - p) +
        2 * ∑ i : Fin (L.pElementaryLength p), (1 - (legendreSym p (θ i) : ZMod 8)) = 4) := by
  obtain ⟨θ, hθ, ⟨f⟩⟩ := exists_isometry_pi_oddCyclic_of_prime_torsion hodd
    (L.discriminantQuadraticModule hEven) (L.isNondegenerate_discriminantQuadraticModule hEven)
    hP.2 hP.natCard_discriminantGroup
  exact ⟨θ, hθ, ⟨f⟩, milgram_legendre_congruence_of_oddCyclic_isometry hodd hEven hsig hθ f⟩

/-- **Rudakov-Shafarevich parity theorem at $p \equiv 3 \pmod{4}$**: for any prime
$p \equiv 3 \pmod{4}$, every even $p$-elementary lattice `L` of signature `(1, 0, 21)` necessarily
has even length $\ell_p(L)$. -/
theorem even_pElementaryLength_of_signature_one_zero_twenty_one_of_mod_four_eq_three {p : ℕ}
    [Fact p.Prime] (hp3 : p % 4 = 3) {L : IntegralLattice V} (hEven : L.IsEven)
    (hP : L.IsPElementary p) (hsig : L.signature = (1, 0, 21)) :
    Even (L.pElementaryLength p) := by
  let _ : L.IsNondegenerate := hP.isNondegenerate
  obtain ⟨θ, hθ, -, hcong⟩ := exists_oddCyclic_pi_isometry_of_signature_one_zero_twenty_one
    (Nat.odd_iff.mpr (by omega)) hEven hP hsig
  have hmod4 := congrArg (ZMod.castHom (by norm_num : 4 ∣ 8) (ZMod 4)) hcong
  simp only [map_add, map_mul, map_sub, map_one, map_natCast, map_ofNat, map_sum,
    map_intCast] at hmod4
  have hsum0 : (2 : ZMod 4) * ∑ i : Fin (L.pElementaryLength p),
      (1 - (legendreSym p (θ i) : ZMod 4)) = 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases legendreSym.eq_one_or_neg_one p
      ((ZMod.isUnit_intCast_iff_isCoprime (θ i) p).2 (hθ i)).ne_zero with hi | hi <;>
      rw [hi] <;> decide
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [hsum0, add_zero, show (p : ZMod 4) = 3 by rw [← ZMod.natCast_mod p 4, hp3]; rfl, h4] at hmod4
  have ha2 : (L.pElementaryLength p : ZMod 4) * (-2 : ZMod 4) = 0 := by linear_combination hmod4
  by_contra hnot; obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hnot; rw [hk] at ha2
  have h20 : (-2 : ZMod 4) = 0 := by push_cast at ha2; linear_combination ha2 + (k : ZMod 4) * h4
  revert h20; decide

/-- Even `5`-elementary lattice $U \oplus E_8(-1)^{\oplus 2} \oplus A_4(-1)$ of signature
`(1, 0, 21)` and odd length $\ell_5 = 1$ at $p = 5 \equiv 1 \pmod{4}$. -/
noncomputable def oddLengthFiveWitness :=
  hyperbolicPlane.orthogonalSum (negativeE₈PairLattice.orthogonalSum (-typeARootLattice 4))

/-- Unfolding equality for `oddLengthFiveWitness`. -/
theorem oddLengthFiveWitness_def : oddLengthFiveWitness =
    hyperbolicPlane.orthogonalSum
      (negativeE₈PairLattice.orthogonalSum (-typeARootLattice 4)) := rfl

/-- `oddLengthFiveWitness` is an even integral lattice. -/
theorem isEven_oddLengthFiveWitness : oddLengthFiveWitness.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane,
    (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_negativeE₈PairLattice,
      (isEven_neg_iff _).mpr (isEven_typeARootLattice 4)⟩⟩

/-- `oddLengthFiveWitness` has signature `(1, 0, 21)`. -/
@[grind =] theorem signature_oddLengthFiveWitness :
    oddLengthFiveWitness.signature = (1, 0, 21) := by
  have hA4 : (typeARootLattice 4).signature = (4, 0, 0) := by
    simpa [(typeARootLattice 4).finrank_carrier] using (isPosDef_typeARootLattice 4).signature_eq
  have hU := hyperbolicPlane_signature; simp only [signature, Prod.mk.injEq] at hA4 hU
  rw [oddLengthFiveWitness_def]; simp [hU.1, hU.2.1, hU.2.2, hA4.1, hA4.2.1, hA4.2.2]

/-- `oddLengthFiveWitness` has discriminant `5`. -/
@[simp, grind =] theorem discriminant_oddLengthFiveWitness :
    oddLengthFiveWitness.discriminant = 5 := by rw [oddLengthFiveWitness_def]; simp

/-- `oddLengthFiveWitness` is `5`-elementary. -/
theorem isPElementary_oddLengthFiveWitness : oddLengthFiveWitness.IsPElementary 5 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  (isPElementary_of_discriminant_eq_prime discriminant_oddLengthFiveWitness).1

/-- `oddLengthFiveWitness` has odd $5$-elementary length `1` (`¬ Even 1`). -/
@[simp, grind =] theorem pElementaryLength_oddLengthFiveWitness :
    oddLengthFiveWitness.pElementaryLength 5 = 1 :=
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  (isPElementary_of_discriminant_eq_prime discriminant_oddLengthFiveWitness).2

/-- `oddLengthFiveWitness` is even, `5`-elementary, of signature `(1, 0, 21)`, and odd-length. -/
theorem not_even_pElementaryLength_oddLengthFiveWitness :
    oddLengthFiveWitness.IsEven ∧ oddLengthFiveWitness.IsPElementary 5 ∧
      oddLengthFiveWitness.signature = (1, 0, 21) ∧
      ¬ Even (oddLengthFiveWitness.pElementaryLength 5) := by
  rw [pElementaryLength_oddLengthFiveWitness]
  exact ⟨isEven_oddLengthFiveWitness, isPElementary_oddLengthFiveWitness,
    signature_oddLengthFiveWitness, by decide⟩

/-- **Legendre determinant product law** for any odd-prime cyclic decomposition of even length
$a = 2\sigma_0$ satisfying the Milgram-Legendre congruence of signature `(1, 0, 21)`:
$\prod_{i=1}^{2\sigma_0} (\theta_i / p) = -(-1 / p)^{\sigma_0}$. -/
theorem prod_legendreSym_of_even_length_congruence {p σ₀ : ℕ} [Fact p.Prime] (hodd : Odd p)
    {θ : Fin (2 * σ₀) → ℤ} (hθ : ∀ i, IsCoprime (p : ℤ) (θ i))
    (hcong : ((2 * σ₀ : ℕ) : ZMod 8) * (1 - p) +
      2 * ∑ i : Fin (2 * σ₀), (1 - (legendreSym p (θ i) : ZMod 8)) = 4) :
    ∏ i : Fin (2 * σ₀), legendreSym p (θ i) = -(legendreSym p (-1)) ^ σ₀ := by
  classical
  have hp2 : p ≠ 2 := by rintro rfl; exact Nat.not_even_iff_odd.mpr hodd even_two
  obtain ⟨t, ht⟩ := hodd
  have hθ0 (i : Fin (2 * σ₀)) : (θ i : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_intCast_iff_isCoprime (θ i) p).2 (hθ i)).ne_zero
  set S : Finset (Fin (2 * σ₀)) := Finset.univ.filter (fun i ↦ legendreSym p (θ i) = -1)
  have hsum : ∑ i : Fin (2 * σ₀), (2 : ZMod 8) * (1 - (legendreSym p (θ i) : ZMod 8)) =
      4 * (S.card : ZMod 8) := by
    rw [show (4 * (S.card : ZMod 8)) = ∑ _ ∈ S, (4 : ZMod 8) by simp [mul_comm],
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ legendreSym p (θ i) = -1)]
    have h1 : ∑ i ∈ S, (2 : ZMod 8) * (1 - (legendreSym p (θ i) : ZMod 8)) = ∑ _ ∈ S, 4 :=
      Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]; decide
    have h2 : ∑ i ∈ Finset.univ.filter (fun i ↦ ¬ legendreSym p (θ i) = -1),
        (2 : ZMod 8) * (1 - (legendreSym p (θ i) : ZMod 8)) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [(legendreSym.eq_one_or_neg_one p (hθ0 i)).resolve_right (Finset.mem_filter.mp hi).2]
        simp
    rw [h1, h2, add_zero]
  rw [Finset.mul_sum, hsum] at hcong
  have h8 : (8 : ZMod 8) = 0 := rfl
  have hterm1 : ((2 * σ₀ : ℕ) : ZMod 8) * (1 - p) = 4 * (σ₀ : ZMod 8) * (t : ZMod 8) := by
    rw [ht]; push_cast; linear_combination (-(σ₀ * t) : ZMod 8) * h8
  rw [hterm1] at hcong
  have h4 : (4 : ZMod 8) * ((σ₀ * t + S.card : ℕ) : ZMod 8) = 4 := by
    push_cast; linear_combination hcong
  have hodd_sum : Odd (σ₀ * t + S.card) := by
    rw [Nat.odd_iff]; by_contra hnot
    obtain ⟨m, hm⟩ : ∃ m, σ₀ * t + S.card = 2 * m := ⟨(σ₀ * t + S.card) / 2, by omega⟩
    rw [hm] at h4
    have h0 : (4 : ZMod 8) = 0 := by push_cast at h4; linear_combination -h4 + (m : ZMod 8) * h8
    revert h0; decide
  have hprod : ∏ i : Fin (2 * σ₀), legendreSym p (θ i) = (-1 : ℤ) ^ S.card := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i ↦ legendreSym p (θ i) = -1),
      Finset.prod_congr rfl fun i hi ↦ (Finset.mem_filter.mp hi).2, Finset.prod_const,
      Finset.prod_eq_one fun i hi ↦
        (legendreSym.eq_one_or_neg_one p (hθ0 i)).resolve_right (Finset.mem_filter.mp hi).2,
      mul_one]
  have hleg_neg1 : legendreSym p (-1) = (-1 : ℤ) ^ t := by
    rw [legendreSym.at_neg_one hp2]; have hmod4 := ZMod.χ₄_nat_mod_four p
    rcases Nat.even_or_odd' t with ⟨u, rfl | rfl⟩
    · rw [show p % 4 = 1 by omega] at hmod4
      rw [hmod4, show ZMod.χ₄ (1 : ℕ) = 1 by decide, pow_mul, neg_one_sq, one_pow]
    · rw [show p % 4 = 3 by omega] at hmod4
      rw [hmod4, show ZMod.χ₄ (3 : ℕ) = -1 by decide, pow_add, pow_mul, neg_one_sq, one_pow,
        one_mul, pow_one]
  rw [hprod, hleg_neg1, ← pow_mul, mul_comm t σ₀]
  have hmul : (-1 : ℤ) ^ (σ₀ * t) * (-1 : ℤ) ^ S.card = -1 := by
    rw [← pow_add, hodd_sum.neg_one_pow]
  have hsq : (-1 : ℤ) ^ (σ₀ * t) * (-1 : ℤ) ^ (σ₀ * t) = 1 := by
    rw [← pow_add, ← two_mul, (even_two_mul _).neg_one_pow]
  calc (-1 : ℤ) ^ S.card = ((-1 : ℤ) ^ (σ₀ * t) * (-1 : ℤ) ^ (σ₀ * t)) * (-1 : ℤ) ^ S.card := by
        rw [hsq, one_mul]
    _ = -(-1 : ℤ) ^ (σ₀ * t) := by rw [mul_assoc, hmul, mul_neg_one]

/-- **Legendre determinant law for Artin supersingular K3 lattices**: for odd prime `p`, every odd
cyclic decomposition of $q_L$ gives $\prod_i (\theta_i / p) = -(-1 / p)^{\sigma_0}$. -/
theorem prod_legendreSym_of_isArtinSupersingularK3Lattice {p σ₀ : ℕ} [Fact p.Prime] (hodd : Odd p)
    {L : IntegralLattice V} [L.IsNondegenerate] (hL : IsArtinSupersingularK3Lattice p σ₀ L)
    {θ : Fin (2 * σ₀) → ℤ} (hθ : ∀ i, IsCoprime (p : ℤ) (θ i))
    (f : FiniteQuadraticModule.Isometry
      (pi fun i : Fin (2 * σ₀) ↦ oddCyclic p hodd (θ i))
      (L.discriminantQuadraticModule hL.isEven)) :
    ∏ i : Fin (2 * σ₀), legendreSym p (θ i) = -(legendreSym p (-1)) ^ σ₀ :=
  prod_legendreSym_of_even_length_congruence hodd hθ
    (milgram_legendre_congruence_of_oddCyclic_isometry hodd hL.isEven hL.signature_eq hθ f)

/-- Specialization of the Legendre determinant law at $\sigma_0 = 1$ when $p \equiv 3 \pmod{4}$:
$\prod_{i=1}^2 (\theta_i / p) = 1$. -/
theorem prod_legendreSym_sigma_one_of_mod_four_eq_three {p : ℕ} [Fact p.Prime] (hp3 : p % 4 = 3)
    {θ : Fin (2 * 1) → ℤ} (hθ : ∀ i, IsCoprime (p : ℤ) (θ i))
    (hcong : ((2 * 1 : ℕ) : ZMod 8) * (1 - p) +
      2 * ∑ i : Fin (2 * 1), (1 - (legendreSym p (θ i) : ZMod 8)) = 4) :
    ∏ i : Fin (2 * 1), legendreSym p (θ i) = 1 := by
  rw [prod_legendreSym_of_even_length_congruence (Nat.odd_iff.mpr (by omega)) hθ hcong, pow_one,
    legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_mod_four p, hp3]; decide

/-- Specialization of the Legendre determinant law at $\sigma_0 = 1$ when $p \equiv 1 \pmod{4}$:
$\prod_{i=1}^2 (\theta_i / p) = -1$. -/
theorem prod_legendreSym_sigma_one_of_mod_four_eq_one {p : ℕ} [Fact p.Prime] (hp1 : p % 4 = 1)
    {θ : Fin (2 * 1) → ℤ} (hθ : ∀ i, IsCoprime (p : ℤ) (θ i))
    (hcong : ((2 * 1 : ℕ) : ZMod 8) * (1 - p) +
      2 * ∑ i : Fin (2 * 1), (1 - (legendreSym p (θ i) : ZMod 8)) = 4) :
    ∏ i : Fin (2 * 1), legendreSym p (θ i) = -1 := by
  rw [prod_legendreSym_of_even_length_congruence (Nat.odd_iff.mpr (by omega)) hθ hcong, pow_one,
    legendreSym.at_neg_one (by omega), ZMod.χ₄_nat_mod_four p, hp1]; decide
end OddPrimeMilgramLegendre

/-! ### Dyadic Nikulin laws at $p = 2$ -/

section DyadicNikulinLaws
variable {V : Type*} [AddCommGroup V] [Module ℚ V]
private theorem twoElementaryAdmissible_of_isPElementary_two {L : IntegralLattice V}
    (hEven : L.IsEven) (hP : L.IsPElementary 2) :
    ∃ δ : ZMod 2,
      (δ = 0 ↔ ∀ x : L.DiscriminantGroup,
        L.discriminantQuadraticMap hEven x + L.discriminantQuadraticMap hEven x = 0) ∧
      TwoElementaryAdmissible δ L.sigPos L.sigNeg (L.pElementaryLength 2) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : L.IsNondegenerate := hP.isNondegenerate
  obtain ⟨e⟩ := hP.nonempty_discriminantGroup_addEquiv
  by_cases h : ∀ x : L.DiscriminantGroup,
      L.discriminantQuadraticMap hEven x + L.discriminantQuadraticMap hEven x = 0
  · exact ⟨0, by simp [h], L.twoElementaryAdmissible_sigPos_sigNeg hEven e (by simp [h])⟩
  · exact ⟨1, by simp [h], L.twoElementaryAdmissible_sigPos_sigNeg hEven e (by simp [h])⟩

/-- **Dyadic parity law at $p = 2$**: every even `2`-elementary lattice `L` of signature
`(1, 0, 21)` has even `2`-elementary length $\ell_2(L)$. -/
theorem even_pElementaryLength_two_of_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hEven : L.IsEven) (hP : L.IsPElementary 2) (hsig : L.signature = (1, 0, 21)) :
    Even (L.pElementaryLength 2) := by
  obtain ⟨h1, -, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  obtain ⟨δ, -, hadm⟩ := twoElementaryAdmissible_of_isPElementary_two hEven hP
  have hp := hadm.parity; rw [h1, h21] at hp
  have ha0 : (L.pElementaryLength 2 : ZMod 2) = 0 := by
    have h22 : ((1 + 21 : ℕ) : ZMod 2) = 0 := by decide
    push_cast at hp h22; linear_combination hp - h22
  exact ZMod.natCast_eq_zero_iff_even.mp ha0

/-- Every even `2`-elementary lattice `L` of signature `(1, 0, 21)` has length
`L.pElementaryLength 2 = 2 * σ₀` for some `1 ≤ σ₀ ≤ 11`. -/
theorem exists_sigma_of_even_two_elementary_signature_one_zero_twenty_one {L : IntegralLattice V}
    (hEven : L.IsEven) (hP : L.IsPElementary 2) (hsig : L.signature = (1, 0, 21)) :
    ∃ σ₀ : ℕ, 1 ≤ σ₀ ∧ σ₀ ≤ 11 ∧ L.pElementaryLength 2 = 2 * σ₀ := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨h1, h22⟩ :=
    one_le_and_pElementaryLength_le_twenty_two_of_signature_one_zero_twenty_one hEven hP hsig
  obtain ⟨σ₀, hσ⟩ := even_pElementaryLength_two_of_signature_one_zero_twenty_one hEven hP hsig
  exact ⟨σ₀, by omega, by omega, by omega⟩

/-- **Dyadic $\sigma_0 = 1$ uniqueness**: for even `2`-elementary `L` of signature `(1, 0, 21)` and
$\ell_2(L) = 2$, $q_L + q_L = 0$ on $A_L$ and $q_L \cong v^{(2)}(2)$ (`dyadicV 1`). -/
theorem discriminantQuadratic_add_self_and_isometry_dyadicV_of_length_two {L : IntegralLattice V}
    [L.IsNondegenerate] (hEven : L.IsEven) (hP : L.IsPElementary 2)
    (hsig : L.signature = (1, 0, 21)) (hlen : L.pElementaryLength 2 = 2) :
    (∀ x : L.DiscriminantGroup,
      L.discriminantQuadraticMap hEven x + L.discriminantQuadraticMap hEven x = 0) ∧
      Nonempty (FiniteQuadraticModule.Isometry (dyadicV 1)
        (L.discriminantQuadraticModule hEven)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨δ, hδ, hadm⟩ := twoElementaryAdmissible_of_isPElementary_two hEven hP
  obtain ⟨h1, -, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  have hq : ∀ x : L.DiscriminantGroup,
      L.discriminantQuadraticMap hEven x + L.discriminantQuadraticMap hEven x = 0 :=
    hδ.mp (hadm.delta_zero_of_a_two hlen (by rw [h1, h21]; decide))
  have hndV : (dyadicV 1).IsNondegenerate := isNondegenerate_dyadicV 1
  refine ⟨hq, (nonempty_isometry_iff_of_two_nsmul_eq_zero hndV
    (L.isNondegenerate_discriminantQuadraticModule hEven)
    (two_nsmul_eq_zero_of_quadratic_add_self_eq_zero hndV dyadicV_one_quadratic_add_self_eq_zero)
    hP.2).mpr ⟨?_, ?_, fun _ ↦ hq, fun _ ↦ dyadicV_one_quadratic_add_self_eq_zero⟩⟩
  · rw [natCard_dyadicV]; change 2 ^ 1 * 2 ^ 1 = Nat.card L.DiscriminantGroup
    rw [hP.natCard_discriminantGroup, hlen]; norm_num
  · rw [gaussSign_dyadicV,
      gaussSign_discriminantQuadraticModule_of_signature_one_zero_twenty_one hEven hsig]; norm_num

/-- **Dyadic $\delta = 0$ upper bound**: if `L` is an even `2`-elementary lattice of signature
`(1, 0, 21)` satisfying $q_L(x) + q_L(x) = 0$ for all $x \in A_L$, then $\ell_2(L) \le 20$. -/
theorem pElementaryLength_two_le_twenty_of_quadratic_add_self_eq_zero {L : IntegralLattice V}
    (hEven : L.IsEven) (hP : L.IsPElementary 2) (hsig : L.signature = (1, 0, 21))
    (hq : ∀ x : L.DiscriminantGroup,
      L.discriminantQuadraticMap hEven x + L.discriminantQuadraticMap hEven x = 0) :
    L.pElementaryLength 2 ≤ 20 := by
  obtain ⟨σ₀, -, hσ11, hlen⟩ :=
    exists_sigma_of_even_two_elementary_signature_one_zero_twenty_one hEven hP hsig
  obtain ⟨δ, hδ, hadm⟩ := twoElementaryAdmissible_of_isPElementary_two hEven hP
  obtain ⟨h1, -, h21⟩ := sig_components_of_one_zero_twenty_one hsig
  have hne22 : L.pElementaryLength 2 ≠ 22 := fun h22 ↦ by
    have h8 := hadm.eight_of_a_eq_rank (hδ.mpr hq) (by rw [h1, h21]; exact h22)
    rw [h1, h21] at h8; revert h8; decide
  omega

/-- Whenever an even `2`-elementary lattice `L` of signature `(1, 0, 21)` satisfies
$q_L(x) + q_L(x) = 0$ for all $x \in A_L$ ($\delta = 0$), `L.pElementaryLength 2 = 2 * σ₀` with
`1 ≤ σ₀ ≤ 10` (so `L` is an Artin supersingular K3 lattice at `(2, σ₀)`). -/
theorem exists_sigma_le_ten_of_quadratic_add_self_eq_zero {L : IntegralLattice V}
    (hEven : L.IsEven) (hP : L.IsPElementary 2) (hsig : L.signature = (1, 0, 21))
    (hq : ∀ x : L.DiscriminantGroup,
      L.discriminantQuadraticMap hEven x + L.discriminantQuadraticMap hEven x = 0) :
    ∃ σ₀ : ℕ, 1 ≤ σ₀ ∧ σ₀ ≤ 10 ∧ L.pElementaryLength 2 = 2 * σ₀ ∧
      IsArtinSupersingularK3Lattice 2 σ₀ L := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨σ₀, h1, -, hlen⟩ :=
    exists_sigma_of_even_two_elementary_signature_one_zero_twenty_one hEven hP hsig
  have hle20 := pElementaryLength_two_le_twenty_of_quadratic_add_self_eq_zero hEven hP hsig hq
  exact ⟨σ₀, h1, by omega, hlen, (isArtinSupersingularK3Lattice_iff_pElementaryLength L).mpr
    ⟨hEven, hP, hsig, h1, by omega, hlen⟩⟩
end DyadicNikulinLaws

/-! ### Explicit Artin supersingular K3 lattice models at $p = 2$ and $p = 4m + 3$ -/

section ExplicitModels
private lemma isEven_smul_aux (n : ℤ) {W : Type*} [AddCommGroup W] [Module ℚ W]
    {L : IntegralLattice W} (hL : L.IsEven) : (n • L).IsEven := by
  rw [isEven_iff_forall_norm]; intro x; obtain ⟨z, hz⟩ := hL.exists_norm_eq_two_mul x
  refine ⟨n * z, ?_⟩
  rw [norm_apply, smul_form, LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul,
    ← L.norm_apply, hz]; push_cast; ring

private lemma sig_hyperbolicPlane_local :
    hyperbolicPlane.sigPos = 1 ∧ hyperbolicPlane.sigNull = 0 ∧ hyperbolicPlane.sigNeg = 1 := by
  simpa only [signature, Prod.mk.injEq] using hyperbolicPlane_signature

private lemma isArtin_sigma_one_of_rank_four {W : Type*} [AddCommGroup W] [Module ℚ W]
    {p : ℕ} {R : IntegralLattice W} (hRE : R.IsEven) (hRP : R.IsPElementary p)
    (hRsig : R.signature = (0, 0, 4)) (hRdisc : R.discriminant = p ^ 2) :
    IsArtinSupersingularK3Lattice p 1
      (hyperbolicPlane.orthogonalSum (negativeE₈PairLattice.orthogonalSum R)) := by
  obtain ⟨hpU, h0U, hnU⟩ := sig_hyperbolicPlane_local
  simp only [signature, Prod.mk.injEq] at hRsig
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane,
      (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_negativeE₈PairLattice, hRE⟩⟩,
    ((hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr
        hyperbolicPlane_discriminant).isPElementary p).orthogonalSum
      ((isUnimodular_negativeE₈PairLattice.isPElementary p).orthogonalSum hRP),
    by simp [hpU, h0U, hnU, hRsig.1, hRsig.2.1, hRsig.2.2], le_rfl, by decide, by simp [hRdisc]⟩

private lemma isArtin_sigma_two_of_rank_four {W : Type*} [AddCommGroup W] [Module ℚ W]
    {p : ℕ} [hp : Fact p.Prime] {R : IntegralLattice W} (hRE : R.IsEven) (hRP : R.IsPElementary p)
    (hRsig : R.signature = (0, 0, 4)) (hRdisc : R.discriminant = p ^ 2) :
    IsArtinSupersingularK3Lattice p 2
      (((p : ℤ) • hyperbolicPlane).orthogonalSum (negativeE₈PairLattice.orthogonalSum R)) := by
  obtain ⟨hpU, h0U, hnU⟩ := sig_hyperbolicPlane_local
  simp only [signature, Prod.mk.injEq] at hRsig
  have hpos : (0 : ℤ) < p := Nat.cast_pos.mpr hp.out.pos
  refine ⟨(isEven_orthogonalSum_iff _ _).mpr ⟨isEven_smul_aux p isEven_hyperbolicPlane,
      (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_negativeE₈PairLattice, hRE⟩⟩,
    ((hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr
        hyperbolicPlane_discriminant).isPElementary_smul p).orthogonalSum
      ((isUnimodular_negativeE₈PairLattice.isPElementary p).orthogonalSum hRP),
    by rw [signature_orthogonalSum, sigPos_smul_of_pos hpos, sigNull_smul hpos.ne',
         sigNeg_smul_of_pos hpos]; simp [hpU, h0U, hnU, hRsig.1, hRsig.2.1, hRsig.2.2],
    by decide, by decide, ?_⟩
  simp only [discriminant_orthogonalSum, discriminant_smul, Int.natAbs_natCast,
    hyperbolicPlane.finrank_carrier, Module.finrank_fin_fun, hyperbolicPlane_discriminant, mul_one,
    discriminant_negativeE₈PairLattice, one_mul, hRdisc]; ring

/-- The negated rank-`4` checkerboard root lattice $D_4(-1) := -D_4$ on `Fin 4 → ℚ`. -/
noncomputable def negativeD₄Lattice : IntegralLattice (Fin 4 → ℚ) := -checkerboardLattice 4

/-- Unfolding equality for `negativeD₄Lattice`. -/
theorem negativeD₄Lattice_def : negativeD₄Lattice = -checkerboardLattice 4 := rfl

/-- $D_4(-1)$ is nondegenerate. -/
instance instIsNondegenerateNegativeD₄Lattice : negativeD₄Lattice.IsNondegenerate :=
  instIsNondegenerateNeg (checkerboardLattice 4)

/-- $D_4(-1)$ is an even integral lattice. -/
theorem isEven_negativeD₄Lattice : negativeD₄Lattice.IsEven :=
  (isEven_neg_iff (checkerboardLattice 4)).mpr (isEven_checkerboardLattice 4)

/-- $D_4(-1)$ is negative definite. -/
theorem isNegDef_negativeD₄Lattice : negativeD₄Lattice.IsNegDef :=
  (isNegDef_neg_iff (checkerboardLattice 4)).mpr (isPosDef_checkerboardLattice 4)

/-- $D_4(-1)$ has `ℤ`-rank `4`. -/
@[simp, grind =] theorem finrank_negativeD₄Lattice : Module.finrank ℤ negativeD₄Lattice = 4 := by
  rw [negativeD₄Lattice_def, finrank_neg, (checkerboardLattice 4).finrank_carrier]; simp

/-- $D_4(-1)$ has discriminant `4`. -/
@[simp, grind =] theorem discriminant_negativeD₄Lattice : negativeD₄Lattice.discriminant = 4 := by
  rw [negativeD₄Lattice_def, discriminant_neg, discriminant_checkerboardLattice]

/-- $D_4(-1)$ has signature `(0, 0, 4)`. -/
@[grind =] theorem signature_negativeD₄Lattice : negativeD₄Lattice.signature = (0, 0, 4) := by
  have hD4 : (checkerboardLattice 4).signature = (4, 0, 0) := by
    simpa [(checkerboardLattice 4).finrank_carrier] using
      (isPosDef_checkerboardLattice 4).signature_eq
  simp only [signature, Prod.mk.injEq] at hD4
  rw [negativeD₄Lattice_def, signature_neg, hD4.1, hD4.2.1, hD4.2.2]

/-- $D_4(-1)$ is `2`-elementary. -/
theorem isPElementary_negativeD₄Lattice : negativeD₄Lattice.IsPElementary 2 := by
  rw [negativeD₄Lattice_def, isPElementary_neg_iff]
  refine ⟨(checkerboardLattice 4).form_nondegenerate, fun x ↦ ?_⟩
  obtain ⟨y, rfl⟩ :=
    (zmodTwoProdAddEquivCheckerboardDiscriminantGroup 4 (by decide : Even 4)).surjective x
  have hy : 2 • y = 0 :=
    Prod.ext (ZModModule.char_nsmul_eq_zero 2 y.1) (ZModModule.char_nsmul_eq_zero 2 y.2)
  rw [← map_nsmul, hy, map_zero]

/-- $D_4(-1)$ has $2$-elementary length `2`. -/
@[simp, grind =] theorem pElementaryLength_negativeD₄Lattice :
    negativeD₄Lattice.pElementaryLength 2 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact negativeD₄Lattice.pElementaryLength_of_discriminant_eq_pow
    (by rw [discriminant_negativeD₄Lattice]; norm_num)

/-- Explicit Artin supersingular K3 lattice model at $(2, 1)$:
$\Lambda_{2, 1} := U \oplus E_8(-1)^{\oplus 2} \oplus D_4(-1)$. -/
noncomputable def artinTwoSigmaOneLattice :=
  hyperbolicPlane.orthogonalSum (negativeE₈PairLattice.orthogonalSum negativeD₄Lattice)

/-- Unfolding equality for `artinTwoSigmaOneLattice`. -/
theorem artinTwoSigmaOneLattice_def :
    artinTwoSigmaOneLattice =
      hyperbolicPlane.orthogonalSum (negativeE₈PairLattice.orthogonalSum negativeD₄Lattice) := rfl

/-- `artinTwoSigmaOneLattice` is nondegenerate. -/
instance instIsNondegenerateArtinTwoSigmaOneLattice : artinTwoSigmaOneLattice.IsNondegenerate :=
  instIsNondegenerateOrthogonalSum hyperbolicPlane
    (negativeE₈PairLattice.orthogonalSum negativeD₄Lattice)

/-- `artinTwoSigmaOneLattice` is an even integral lattice. -/
theorem isEven_artinTwoSigmaOneLattice : artinTwoSigmaOneLattice.IsEven :=
  (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_hyperbolicPlane,
    (isEven_orthogonalSum_iff _ _).mpr ⟨isEven_negativeE₈PairLattice, isEven_negativeD₄Lattice⟩⟩

/-- `artinTwoSigmaOneLattice` is an Artin supersingular K3 lattice at `(2, 1)`. -/
theorem isArtinSupersingularK3Lattice_artinTwoSigmaOneLattice :
    IsArtinSupersingularK3Lattice 2 1 artinTwoSigmaOneLattice :=
  isArtin_sigma_one_of_rank_four isEven_negativeD₄Lattice isPElementary_negativeD₄Lattice
    signature_negativeD₄Lattice discriminant_negativeD₄Lattice

/-- The discriminant quadratic module of `artinTwoSigmaOneLattice` is isometric to `dyadicV 1`. -/
theorem nonempty_isometry_dyadicV_artinTwoSigmaOneLattice :
    Nonempty (FiniteQuadraticModule.Isometry (dyadicV 1)
      (artinTwoSigmaOneLattice.discriminantQuadraticModule isEven_artinTwoSigmaOneLattice)) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hA := isArtinSupersingularK3Lattice_artinTwoSigmaOneLattice
  (discriminantQuadratic_add_self_and_isometry_dyadicV_of_length_two
    isEven_artinTwoSigmaOneLattice hA.isPElementary hA.signature_eq hA.pElementaryLength_eq).2

/-- Explicit Artin supersingular K3 lattice model at $(2, 2)$:
$\Lambda_{2, 2} := (2 \cdot U) \oplus E_8(-1)^{\oplus 2} \oplus D_4(-1)$. -/
noncomputable def artinTwoSigmaTwoLattice :=
  ((2 : ℤ) • hyperbolicPlane).orthogonalSum (negativeE₈PairLattice.orthogonalSum negativeD₄Lattice)

/-- Unfolding equality for `artinTwoSigmaTwoLattice`. -/
theorem artinTwoSigmaTwoLattice_def : artinTwoSigmaTwoLattice =
    ((2 : ℤ) • hyperbolicPlane).orthogonalSum
      (negativeE₈PairLattice.orthogonalSum negativeD₄Lattice) := rfl

/-- `artinTwoSigmaTwoLattice` is an Artin supersingular K3 lattice at `(2, 2)`. -/
theorem isArtinSupersingularK3Lattice_artinTwoSigmaTwoLattice :
    IsArtinSupersingularK3Lattice 2 2 artinTwoSigmaTwoLattice :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isArtin_sigma_two_of_rank_four isEven_negativeD₄Lattice isPElementary_negativeD₄Lattice
    signature_negativeD₄Lattice discriminant_negativeD₄Lattice

/-- The symmetric `2 × 2` integral Gram matrix
$G_m = \begin{pmatrix} 2 & 1 \\ 1 & 2m + 2 \end{pmatrix}$ of determinant $4m + 3$. -/
def binary3Mod4Matrix (m : ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2 * (m : ℤ) + 2)

/-- Unfolding equality for `binary3Mod4Matrix m`. -/
theorem binary3Mod4Matrix_def (m : ℕ) :
    binary3Mod4Matrix m = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then 1 else 2 * (m : ℤ) + 2) := rfl

/-- The `(0, 0)` entry of `binary3Mod4Matrix m` is `2`. -/
@[simp, grind =] theorem binary3Mod4Matrix_zero_zero (m : ℕ) : binary3Mod4Matrix m 0 0 = 2 := rfl

/-- The `(0, 1)` entry of `binary3Mod4Matrix m` is `1`. -/
@[simp, grind =] theorem binary3Mod4Matrix_zero_one (m : ℕ) : binary3Mod4Matrix m 0 1 = 1 := rfl

/-- The `(1, 0)` entry of `binary3Mod4Matrix m` is `1`. -/
@[simp, grind =] theorem binary3Mod4Matrix_one_zero (m : ℕ) : binary3Mod4Matrix m 1 0 = 1 := rfl

/-- The `(1, 1)` entry of `binary3Mod4Matrix m` is `2 * (m : ℤ) + 2`. -/
@[simp, grind =] theorem binary3Mod4Matrix_one_one (m : ℕ) :
    binary3Mod4Matrix m 1 1 = 2 * (m : ℤ) + 2 := rfl

/-- `binary3Mod4Matrix m` is symmetric for every `m : ℕ`. -/
theorem isSymm_binary3Mod4Matrix (m : ℕ) : (binary3Mod4Matrix m).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The determinant of `binary3Mod4Matrix m` is `4 * (m : ℤ) + 3`. -/
@[simp, grind =] theorem det_binary3Mod4Matrix (m : ℕ) :
    (binary3Mod4Matrix m).det = 4 * (m : ℤ) + 3 := by
  rw [Matrix.det_fin_two, binary3Mod4Matrix_zero_zero, binary3Mod4Matrix_zero_one,
    binary3Mod4Matrix_one_zero, binary3Mod4Matrix_one_one]; ring

/-- The rank-`2` positive definite even integral lattice $K_m$ on `Fin 2 → ℚ` with Gram matrix
`binary3Mod4Matrix m` of determinant $4m + 3$. -/
noncomputable def binary3Mod4Lattice (m : ℕ) : IntegralLattice (Fin 2 → ℚ) :=
  ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (binary3Mod4Matrix m) (isSymm_binary3Mod4Matrix m)

/-- Unfolding equality for `binary3Mod4Lattice m`. -/
theorem binary3Mod4Lattice_def (m : ℕ) : binary3Mod4Lattice m =
    ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (binary3Mod4Matrix m) (isSymm_binary3Mod4Matrix m) := rfl

private lemma det_binary3Mod4Matrix_ne_zero (m : ℕ) :
    @Matrix.det (Fin 2) (Classical.decEq (Fin 2)) _ ℤ _ (binary3Mod4Matrix m) ≠ 0 := by
  have hd := det_binary3Mod4Matrix m
  convert (show (4 * (m : ℤ) + 3) ≠ 0 by omega) using 2; rw [← hd]; congr!

/-- `binary3Mod4Lattice m` is nondegenerate. -/
instance instIsNondegenerateBinary3Mod4Lattice (m : ℕ) : (binary3Mod4Lattice m).IsNondegenerate :=
  isNondegenerate_ofGramMatrix (Pi.basisFun ℚ (Fin 2)) (binary3Mod4Matrix m)
    (isSymm_binary3Mod4Matrix m) (det_binary3Mod4Matrix_ne_zero m)

/-- `binary3Mod4Lattice m` has `ℤ`-rank `2`. -/
@[simp] theorem finrank_binary3Mod4Lattice (m : ℕ) :
    Module.finrank ℤ (binary3Mod4Lattice m) = 2 := by
  rw [(binary3Mod4Lattice m).finrank_carrier]; simp

/-- `binary3Mod4Lattice m` is even. -/
theorem isEven_binary3Mod4Lattice (m : ℕ) : (binary3Mod4Lattice m).IsEven := by
  rw [binary3Mod4Lattice_def, isEven_ofGramMatrix_iff]; intro i; fin_cases i
  · exact even_two
  · exact ⟨(m : ℤ) + 1, by change binary3Mod4Matrix m 1 1 = _; rw [binary3Mod4Matrix_one_one]; ring⟩

/-- `binary3Mod4Lattice m` is positive definite. -/
theorem isPosDef_binary3Mod4Lattice (m : ℕ) : (binary3Mod4Lattice m).IsPosDef := by
  rw [binary3Mod4Lattice_def, isPosDef_ofGramMatrix_iff, Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> rfl, fun x hx ↦ ?_⟩
  have hx01 : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext fun i ↦ by fin_cases i <;> simp [h])
  have hexpand : star x ⬝ᵥ ((binary3Mod4Matrix m).map (Int.cast : ℤ → ℚ)).mulVec x =
      2 * (x 0 + x 1 / 2) ^ 2 + ((4 * (m : ℚ) + 3) / 2) * (x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.map_apply,
      binary3Mod4Matrix_zero_zero, binary3Mod4Matrix_zero_one, binary3Mod4Matrix_one_zero,
      binary3Mod4Matrix_one_one]; push_cast; ring
  rw [hexpand]
  by_cases h1 : x 1 = 0
  · rw [h1]; linarith [sq_pos_of_ne_zero (hx01.resolve_right (not_not.mpr h1))]
  · linarith [show (0 : ℚ) < ((4 * (m : ℚ) + 3) / 2) * (x 1) ^ 2 from
        mul_pos (by positivity) (sq_pos_of_ne_zero h1),
      show (0 : ℚ) ≤ 2 * (x 0 + x 1 / 2) ^ 2 by positivity]

/-- `binary3Mod4Lattice m` has signature `(2, 0, 0)`. -/
@[grind =] theorem signature_binary3Mod4Lattice (m : ℕ) :
    (binary3Mod4Lattice m).signature = (2, 0, 0) := by
  simpa only [finrank_binary3Mod4Lattice] using (isPosDef_binary3Mod4Lattice m).signature_eq

/-- `binary3Mod4Lattice m` has discriminant `4 * m + 3`. -/
@[simp, grind =] theorem discriminant_binary3Mod4Lattice (m : ℕ) :
    (binary3Mod4Lattice m).discriminant = 4 * m + 3 := by
  rw [binary3Mod4Lattice_def, discriminant_ofGramMatrix, det_binary3Mod4Matrix]; omega

/-- When $p = 4m + 3$ is prime, `binary3Mod4Lattice m` is $(4m + 3)$-elementary. -/
theorem isPElementary_binary3Mod4Lattice (m : ℕ) [Fact (4 * m + 3).Prime] :
    (binary3Mod4Lattice m).IsPElementary (4 * m + 3) :=
  (isPElementary_of_discriminant_eq_prime (discriminant_binary3Mod4Lattice m)).1

/-- When $p = 4m + 3$ is prime, `binary3Mod4Lattice m` has $(4m + 3)$-elementary length `1`. -/
@[simp, grind =] theorem pElementaryLength_binary3Mod4Lattice (m : ℕ) [Fact (4 * m + 3).Prime] :
    (binary3Mod4Lattice m).pElementaryLength (4 * m + 3) = 1 :=
  (isPElementary_of_discriminant_eq_prime (discriminant_binary3Mod4Lattice m)).2

/-- Explicit Artin supersingular K3 lattice model at $(4m + 3, 1)$ when $4m + 3$ is prime:
$\Lambda_{p, 1} := U \oplus E_8(-1)^{\oplus 2} \oplus ((-K_m) \oplus (-K_m))$. -/
noncomputable def artin3Mod4SigmaOneLattice (m : ℕ) :=
  hyperbolicPlane.orthogonalSum (negativeE₈PairLattice.orthogonalSum
    ((-binary3Mod4Lattice m).orthogonalSum (-binary3Mod4Lattice m)))

/-- Unfolding equality for `artin3Mod4SigmaOneLattice m`. -/
theorem artin3Mod4SigmaOneLattice_def (m : ℕ) : artin3Mod4SigmaOneLattice m =
    hyperbolicPlane.orthogonalSum (negativeE₈PairLattice.orthogonalSum
      ((-binary3Mod4Lattice m).orthogonalSum (-binary3Mod4Lattice m))) := rfl

/-- When $4m + 3$ is prime, `artin3Mod4SigmaOneLattice m` is an Artin supersingular K3 lattice at
`(4 * m + 3, 1)` (discriminant $(4m + 3)^2$). -/
theorem isArtinSupersingularK3Lattice_artin3Mod4SigmaOneLattice (m : ℕ) [Fact (4 * m + 3).Prime] :
    IsArtinSupersingularK3Lattice (4 * m + 3) 1 (artin3Mod4SigmaOneLattice m) := by
  have hK := signature_binary3Mod4Lattice m; simp only [signature, Prod.mk.injEq] at hK
  exact isArtin_sigma_one_of_rank_four
    ((isEven_orthogonalSum_iff _ _).mpr ⟨(isEven_neg_iff _).mpr (isEven_binary3Mod4Lattice m),
      (isEven_neg_iff _).mpr (isEven_binary3Mod4Lattice m)⟩)
    ((isPElementary_binary3Mod4Lattice m).neg.orthogonalSum
      (isPElementary_binary3Mod4Lattice m).neg)
    (by simp [hK.1, hK.2.1, hK.2.2]) (by simp [pow_two])

/-- Explicit Artin supersingular K3 lattice model at $(4m + 3, 2)$ when $4m + 3$ is prime:
$\Lambda_{p, 2} := ((4m + 3) \cdot U) \oplus E_8(-1)^{\oplus 2} \oplus ((-K_m) \oplus (-K_m))$. -/
noncomputable def artin3Mod4SigmaTwoLattice (m : ℕ) :=
  (((4 * m + 3 : ℕ) : ℤ) • hyperbolicPlane).orthogonalSum (negativeE₈PairLattice.orthogonalSum
    ((-binary3Mod4Lattice m).orthogonalSum (-binary3Mod4Lattice m)))

/-- Unfolding equality for `artin3Mod4SigmaTwoLattice m`. -/
theorem artin3Mod4SigmaTwoLattice_def (m : ℕ) : artin3Mod4SigmaTwoLattice m =
    (((4 * m + 3 : ℕ) : ℤ) • hyperbolicPlane).orthogonalSum (negativeE₈PairLattice.orthogonalSum
      ((-binary3Mod4Lattice m).orthogonalSum (-binary3Mod4Lattice m))) := rfl

/-- When $4m + 3$ is prime, `artin3Mod4SigmaTwoLattice m` is an Artin supersingular K3 lattice at
`(4 * m + 3, 2)` (discriminant $(4m + 3)^4$). -/
theorem isArtinSupersingularK3Lattice_artin3Mod4SigmaTwoLattice (m : ℕ) [Fact (4 * m + 3).Prime] :
    IsArtinSupersingularK3Lattice (4 * m + 3) 2 (artin3Mod4SigmaTwoLattice m) := by
  have hK := signature_binary3Mod4Lattice m; simp only [signature, Prod.mk.injEq] at hK
  exact isArtin_sigma_two_of_rank_four
    ((isEven_orthogonalSum_iff _ _).mpr ⟨(isEven_neg_iff _).mpr (isEven_binary3Mod4Lattice m),
      (isEven_neg_iff _).mpr (isEven_binary3Mod4Lattice m)⟩)
    ((isPElementary_binary3Mod4Lattice m).neg.orthogonalSum
      (isPElementary_binary3Mod4Lattice m).neg)
    (by simp [hK.1, hK.2.1, hK.2.2]) (by simp [pow_two])

/-! ### Nontriviality and negative witnesses -/
/-- Negative `[Nontrivial]` witness: the standard K3 lattice $\Lambda_{\mathrm{K3}}$ has signature
`(3, 0, 19) ≠ (1, 0, 21)`, so is not an Artin supersingular K3 lattice for any `(p, σ₀)`. -/
theorem not_isArtinSupersingularK3Lattice_k3Lattice (p σ₀ : ℕ) :
    ¬ IsArtinSupersingularK3Lattice p σ₀ k3Lattice := fun h ↦ by
  have hsig := h.signature_eq; rw [signature_k3Lattice] at hsig
  exact absurd (congrArg Prod.fst hsig) (by decide)

/-- Positive and negative witnesses for `IsPElementary 2` ($D_4(-1)$ vs.\ $3 \cdot U$). -/
theorem exists_isPElementary_and_not_isPElementary :
    (∃ L : IntegralLattice (Fin 4 → ℚ), L.IsPElementary 2) ∧
      (∃ M : IntegralLattice (Fin 2 → ℚ), ¬ M.IsPElementary 2) := by
  refine ⟨⟨negativeD₄Lattice, isPElementary_negativeD₄Lattice⟩,
    ⟨(3 : ℤ) • hyperbolicPlane, fun h2 ↦ ?_⟩⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdisc := h2.discriminant_eq_pow
  rw [discriminant_smul, hyperbolicPlane.finrank_carrier, Module.finrank_fin_fun,
    hyperbolicPlane_discriminant, mul_one] at hdisc
  have h9 : 9 = 2 ^ ((3 : ℤ) • hyperbolicPlane).pElementaryLength 2 := by simpa using hdisc
  have hmod := congrArg (· % 2) h9
  rcases Nat.eq_zero_or_pos (((3 : ℤ) • hyperbolicPlane).pElementaryLength 2) with h0 | hpos
  · rw [h0] at h9; omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'; rw [hk, pow_succ'] at hmod; omega

/-- Explicit Artin supersingular K3 witnesses at `(2, 1)`, `(2, 2)`, `(3, 1)`, and `(3, 2)`. -/
theorem exists_artinSupersingularK3Lattice_models :
    IsArtinSupersingularK3Lattice 2 1 artinTwoSigmaOneLattice ∧
      IsArtinSupersingularK3Lattice 2 2 artinTwoSigmaTwoLattice ∧
      IsArtinSupersingularK3Lattice 3 1 (artin3Mod4SigmaOneLattice 0) ∧
      IsArtinSupersingularK3Lattice 3 2 (artin3Mod4SigmaTwoLattice 0) :=
  have : Fact (Nat.Prime (4 * 0 + 3)) := ⟨by decide⟩
  ⟨isArtinSupersingularK3Lattice_artinTwoSigmaOneLattice,
    isArtinSupersingularK3Lattice_artinTwoSigmaTwoLattice,
    isArtinSupersingularK3Lattice_artin3Mod4SigmaOneLattice 0,
    isArtinSupersingularK3Lattice_artin3Mod4SigmaTwoLattice 0⟩
end ExplicitModels

end AlgebraicGeometry
