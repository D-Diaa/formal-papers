module

public import PaperLib.KnotTheory.JonesPolynomial.Basic
import PaperLib.KnotTheory.JonesPolynomial.SpecialValues
import TauCeti.KnotTheory.Markov.Skein

/-!
# Discrete Symmetries, Sign Parity, and Classical Evaluations of Jimbo Braid Traces

This module establishes the discrete symmetries, Markov-quotient descent, parameter-negation parity
laws, and classical $q = 1$ cycle-counting specializations of the Jimbo braid representation
`TauCeti.KnotTheory.jimbo` and its Turaev-enhanced traces (`TauCeti.KnotTheory.jimboWeightedTrace`,
`TauCeti.MarkovBraid.jimboTrace`, and `TauCeti.MarkovBraid.jimboReducedTrace`), proved under
standard Lean axioms.

## Main definitions

- `PaperLib.KnotTheory.jimboOrderDualEquiv`: order-dual word-space isomorphism
  `((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → ιᵒᵈ) →₀ R)`.
- `PaperLib.KnotTheory.jimboChargeConj`: `Fin N` charge-conjugation involution
  `((Fin n → Fin N) →₀ R) ≃ₗ[R] ((Fin n → Fin N) →₀ R)`.
- `PaperLib.KnotTheory.jimboBraidInvariant`: writhe-normalized $N$-colour Jimbo trace
  descended to `Quot TauCeti.MarkovEquiv`.
- `PaperLib.KnotTheory.jimboReducedBraidInvariant`: reduced $N$-colour Jimbo trace descended to
  `Quot TauCeti.MarkovEquiv`.
- `PaperLib.KnotTheory.orbitColoringEquiv`: bijection between colourings of cycle orbits of
  `π : Equiv.Perm (Fin n)` and words fixed under `π⁻¹`.

## Main results

- **Quotient descent and equivalences**: `PaperLib.KnotTheory.jimboOrderDualEquiv_single`,
  `PaperLib.KnotTheory.jimboOrderDualEquiv_symm_single`,
  `PaperLib.KnotTheory.jimboOrderDualEquiv_apply`,
  `PaperLib.KnotTheory.jimboOrderDualEquiv_symm_apply`,
  `PaperLib.KnotTheory.jimboChargeConj_single`, `PaperLib.KnotTheory.jimboChargeConj_apply`,
  `PaperLib.KnotTheory.jimboChargeConj_symm`,
  `PaperLib.KnotTheory.jimboChargeConj_jimboChargeConj`,
  `PaperLib.KnotTheory.jimboBraidInvariant_mk`,
  `PaperLib.KnotTheory.jimboReducedBraidInvariant_mk`.
- **Mirror duality and charge conjugation**:
  `PaperLib.KnotTheory.jimboOrderDualEquiv_conj_jimboGenerator_inv`,
  `PaperLib.KnotTheory.jimboOrderDualEquiv_conj_jimboUnit`,
  `PaperLib.KnotTheory.jimboOrderDualEquiv_conj_jimbo_inv`,
  `PaperLib.KnotTheory.jimboOrderDualEquiv_symm_jimbo_inv_apply`,
  `PaperLib.KnotTheory.jimboWeight_rev`, `PaperLib.KnotTheory.sum_jimboWeight_inv`,
  `PaperLib.KnotTheory.jimboChargeConj_conj_jimboEnhancement`,
  `PaperLib.KnotTheory.jimboChargeConj_conj_jimbo_inv`,
  `PaperLib.KnotTheory.jimboWeightedTrace_mirror`, `PaperLib.MarkovBraid.jimboTrace_mirror`,
  `PaperLib.MarkovBraid.jimboReducedTrace_mirror`,
  `PaperLib.MarkovBraid.IsAmphicheiral.jimboTrace_inv`,
  `PaperLib.MarkovBraid.IsAmphicheiral.jimboReducedTrace_inv`.
- **Transpose symmetry and reversal invariance**:
  `PaperLib.KnotTheory.jimboGenerator_single_apply_comm`,
  `PaperLib.KnotTheory.jimbo_reverse_single_apply`,
  `PaperLib.KnotTheory.jimboWeightedTrace_reverse`, `PaperLib.MarkovBraid.jimboTrace_reverse`,
  `PaperLib.MarkovBraid.jimboReducedTrace_reverse`.
- **Parameter-negation parity laws**: `PaperLib.KnotTheory.jimboWeight_neg`,
  `PaperLib.KnotTheory.sum_jimboWeight_neg`, `PaperLib.MarkovBraid.jimboTrace_neg`,
  `PaperLib.MarkovBraid.jimboReducedTrace_neg`, `PaperLib.MarkovBraid.jimboTrace_neg_of_odd`,
  `PaperLib.MarkovBraid.jimboReducedTrace_neg_of_odd`,
  `PaperLib.MarkovBraid.jimboReducedTrace_neg_of_even`,
  `PaperLib.MarkovBraid.jimboReducedTrace_neg_of_odd_componentCount`,
  `PaperLib.MarkovBraid.IsKnot.jimboReducedTrace_neg`.
- **Classical $q = 1$ cycle-counting evaluations**:
  `PaperLib.KnotTheory.orbitColoringEquiv_apply`,
  `PaperLib.KnotTheory.orbitColoringEquiv_symm_apply`,
  `PaperLib.KnotTheory.card_fixed_colorings_eq_pow_orbitCount`,
  `PaperLib.KnotTheory.jimboWeightedTrace_one_eq_pow_orbitCount`,
  `PaperLib.MarkovBraid.jimboTrace_one_param`, `PaperLib.MarkovBraid.jimboReducedTrace_one_param`,
  `PaperLib.MarkovBraid.IsKnot.jimboReducedTrace_one_param`.

## References

- M. Jimbo, *A q-analogue of U(gl(N+1)), Hecke algebra, and the Yang-Baxter equation*,
  Letters in Mathematical Physics (1986), doi:10.1007/bf00400222.
- V. F. R. Jones, *Hecke Algebra Representations of Braid Groups and Link Polynomials*,
  Annals of Mathematics (1987), doi:10.2307/1971403.
- W. B. R. Lickorish and K. C. Millett, *A polynomial invariant of oriented links*,
  Topology (1987), doi:10.1016/0040-9383(87)90025-5.
- V. G. Turaev, *The Yang-Baxter equation and invariants of links*,
  Inventiones mathematicae (1988), doi:10.1007/bf01393746.
- C. Kassel, *Quantum groups*, Graduate Texts in Mathematics, vol. 155, Springer-Verlag,
  New York, 1995, ISBN 0-387-94370-6, doi:10.1007/978-1-4612-0783-2, MR1321145.
-/

public section

open Function Finsupp
open scoped BigOperators

namespace PaperLib

open TauCeti

/-! ### Order-dual transport, charge conjugation, and Markov-quotient invariants -/

namespace KnotTheory

open TauCeti TauCeti.KnotTheory

section SemiringEquivs

variable (R : Type*) [Semiring R]

/-- The canonical $R$-linear isomorphism between the $n$-strand word module over $\iota$ and the
$n$-strand word module over the order dual $\iota^{\mathrm{op}}$, induced by coordinatewise
application of `OrderDual.toDual`. -/
noncomputable def jimboOrderDualEquiv (ι : Type*) (n : ℕ) :
    ((Fin n → ι) →₀ R) ≃ₗ[R] ((Fin n → ιᵒᵈ) →₀ R) :=
  Finsupp.domLCongr (Equiv.piCongrRight fun _ ↦ OrderDual.toDual)

/-- Defining equation for `jimboOrderDualEquiv` via `Finsupp.domLCongr`. -/
theorem jimboOrderDualEquiv_def (ι : Type*) (n : ℕ) :
    jimboOrderDualEquiv R ι n =
      Finsupp.domLCongr (Equiv.piCongrRight fun _ ↦ OrderDual.toDual) := (rfl)

/-- `jimboOrderDualEquiv` sends a basis word `single w c` to `single (OrderDual.toDual ∘ w) c`. -/
@[simp, grind =]
theorem jimboOrderDualEquiv_single (ι : Type*) (n : ℕ) (w : Fin n → ι) (c : R) :
    jimboOrderDualEquiv R ι n (single w c) = single (OrderDual.toDual ∘ w) c := by
  rw [jimboOrderDualEquiv_def, Finsupp.domLCongr_single]; rfl

/-- `(jimboOrderDualEquiv R ι n).symm` sends `single w c` to `single (OrderDual.ofDual ∘ w) c`. -/
@[simp, grind =]
theorem jimboOrderDualEquiv_symm_single (ι : Type*) (n : ℕ) (w : Fin n → ιᵒᵈ) (c : R) :
    (jimboOrderDualEquiv R ι n).symm (single w c) = single (OrderDual.ofDual ∘ w) c := by
  rw [jimboOrderDualEquiv_def, Finsupp.domLCongr_symm, Finsupp.domLCongr_single]; rfl

/-- Coordinatewise evaluation of `jimboOrderDualEquiv R ι n v` at `w : Fin n → ιᵒᵈ`. -/
@[simp, grind =]
theorem jimboOrderDualEquiv_apply (ι : Type*) (n : ℕ) (v : (Fin n → ι) →₀ R) (w : Fin n → ιᵒᵈ) :
    jimboOrderDualEquiv R ι n v w = v (OrderDual.ofDual ∘ w) := by
  rw [jimboOrderDualEquiv_def, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rfl

/-- Coordinatewise evaluation of `(jimboOrderDualEquiv R ι n).symm v` at `w : Fin n → ι`. -/
@[simp, grind =]
theorem jimboOrderDualEquiv_symm_apply (ι : Type*) (n : ℕ)
    (v : (Fin n → ιᵒᵈ) →₀ R) (w : Fin n → ι) :
    (jimboOrderDualEquiv R ι n).symm v w = v (OrderDual.toDual ∘ w) := by
  rw [jimboOrderDualEquiv_def, Finsupp.domLCongr_symm, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

/-- Charge conjugation on the $n$-strand, $N$-colour word module `((Fin n → Fin N) →₀ R)`, sending
each basis word $w$ to $\mathrm{rev}_N \circ w$ via coordinatewise colour reversal `Fin.revPerm`. -/
noncomputable def jimboChargeConj (N n : ℕ) :
    ((Fin n → Fin N) →₀ R) ≃ₗ[R] ((Fin n → Fin N) →₀ R) :=
  Finsupp.domLCongr (Equiv.piCongrRight fun _ ↦ Fin.revPerm)

/-- Defining equation for `jimboChargeConj` via `Finsupp.domLCongr` and `Fin.revPerm`. -/
theorem jimboChargeConj_def (N n : ℕ) :
    jimboChargeConj R N n =
      Finsupp.domLCongr (Equiv.piCongrRight fun _ ↦ Fin.revPerm) := (rfl)

/-- `jimboChargeConj` sends a basis word `single w c` to `single (Fin.rev ∘ w) c`. -/
@[simp, grind =]
theorem jimboChargeConj_single (N n : ℕ) (w : Fin n → Fin N) (c : R) :
    jimboChargeConj R N n (single w c) = single (Fin.rev ∘ w) c := by
  rw [jimboChargeConj_def, Finsupp.domLCongr_single]; rfl

/-- Coordinatewise evaluation of `jimboChargeConj R N n v` at `w : Fin n → Fin N`. -/
@[simp, grind =]
theorem jimboChargeConj_apply (N n : ℕ) (v : (Fin n → Fin N) →₀ R) (w : Fin n → Fin N) :
    jimboChargeConj R N n v w = v (Fin.rev ∘ w) := by
  rw [jimboChargeConj_def, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply]
  rfl

/-- Charge conjugation `jimboChargeConj R N n` is self-inverse. -/
@[simp, grind =]
theorem jimboChargeConj_symm (N n : ℕ) :
    (jimboChargeConj R N n).symm = jimboChargeConj R N n := by
  ext v w
  rw [jimboChargeConj_apply, jimboChargeConj_def, Finsupp.domLCongr_symm, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
  rfl

/-- Charge conjugation `jimboChargeConj R N n` is an involution. -/
@[simp, grind =]
theorem jimboChargeConj_jimboChargeConj (N n : ℕ) (v : (Fin n → Fin N) →₀ R) :
    jimboChargeConj R N n (jimboChargeConj R N n v) = v := by
  simpa only [jimboChargeConj_symm] using (jimboChargeConj R N n).symm_apply_apply v

end SemiringEquivs

/-- The writhe-normalized $N$-colour Jimbo trace descended to the quotient `Quot MarkovEquiv` of
unframed Markov equivalence classes. -/
noncomputable def jimboBraidInvariant {R : Type*} [CommRing R] (N : ℕ) (q : Rˣ) :
    Quot MarkovEquiv → R :=
  Quot.lift (fun β : MarkovBraid ↦ β.jimboTrace (N := N) q) (fun _ _ h ↦ h.jimboTrace_eq q)

/-- Defining equation for `jimboBraidInvariant`. -/
theorem jimboBraidInvariant_def {R : Type*} [CommRing R] (N : ℕ) (q : Rˣ) :
    jimboBraidInvariant N q =
      Quot.lift (fun β : MarkovBraid ↦ β.jimboTrace (N := N) q)
        (fun _ _ h ↦ h.jimboTrace_eq q) := (rfl)

/-- Evaluating `jimboBraidInvariant N q` on a quotient class `Quot.mk MarkovEquiv β`. -/
@[simp, grind =]
theorem jimboBraidInvariant_mk {R : Type*} [CommRing R] (N : ℕ) (q : Rˣ) (β : MarkovBraid) :
    jimboBraidInvariant N q (Quot.mk MarkovEquiv β) = β.jimboTrace (N := N) q := (rfl)

/-- The reduced $N$-colour Jimbo trace over a field $K$ descended to the quotient
`Quot MarkovEquiv` of unframed Markov equivalence classes. -/
noncomputable def jimboReducedBraidInvariant {K : Type*} [Field K] (N : ℕ) (q : Kˣ) :
    Quot MarkovEquiv → K :=
  Quot.lift (fun β : MarkovBraid ↦ β.jimboReducedTrace (N := N) q)
    (fun _ _ h ↦ h.jimboReducedTrace_eq q)

/-- Defining equation for `jimboReducedBraidInvariant`. -/
theorem jimboReducedBraidInvariant_def {K : Type*} [Field K] (N : ℕ) (q : Kˣ) :
    jimboReducedBraidInvariant N q =
      Quot.lift (fun β : MarkovBraid ↦ β.jimboReducedTrace (N := N) q)
        (fun _ _ h ↦ h.jimboReducedTrace_eq q) := (rfl)

/-- Evaluating `jimboReducedBraidInvariant N q` on a quotient class `Quot.mk MarkovEquiv β`. -/
@[simp, grind =]
theorem jimboReducedBraidInvariant_mk {K : Type*} [Field K] (N : ℕ) (q : Kˣ) (β : MarkovBraid) :
    jimboReducedBraidInvariant N q (Quot.mk MarkovEquiv β) = β.jimboReducedTrace (N := N) q := (rfl)
/-! ### Order-dual inversion, charge conjugation, and mirror duality -/

section OrderDualMirror

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- Conjugating the Jimbo $R$-matrix over the opposite linear order $\iota^{\mathrm{op}}$ at
parameter $q^{-1}$ by `jimboOrderDualEquiv` yields `jimboGenerator q j k + (q⁻¹ - q) • 1`
(which equals the inverse of `jimboGenerator q j k` whenever $j \neq k$). -/
theorem jimboOrderDualEquiv_conj_jimboGenerator_inv (q : Rˣ) (j k : Fin n) :
    (jimboOrderDualEquiv R ι n).symm.toLinearMap ∘ₗ
        jimboGenerator (ι := ιᵒᵈ) q⁻¹ j k ∘ₗ
        (jimboOrderDualEquiv R ι n).toLinearMap =
      jimboGenerator (ι := ι) q j k + (((q⁻¹ : Rˣ) : R) - q) • 1 := by
  ext w : 2
  simp only [LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
    LinearEquiv.coe_coe, jimboOrderDualEquiv_single, jimboGenerator_single_one,
    LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
  have hswap :
      (OrderDual.toDual ∘ w) ∘ Equiv.swap j k = OrderDual.toDual ∘ (w ∘ Equiv.swap j k) := rfl
  have hof :
      OrderDual.ofDual ∘ (OrderDual.toDual ∘ (w ∘ Equiv.swap j k)) = w ∘ Equiv.swap j k := rfl
  have hof0 : OrderDual.ofDual ∘ (OrderDual.toDual ∘ w) = w := rfl
  rcases lt_trichotomy (w j) (w k) with hlt | heq | hgt
  · have hne : OrderDual.toDual (w j) ≠ OrderDual.toDual (w k) := by simpa using hlt.ne
    have hnlt : ¬ (OrderDual.toDual (w j) < OrderDual.toDual (w k)) := by simpa using hlt.le
    simp only [hne, hnlt, hlt.ne, hlt, ↓reduceIte, hswap, inv_inv, map_add, map_smul,
      jimboOrderDualEquiv_symm_single, hof, hof0]
  · simp only [heq, ↓reduceIte, map_smul, jimboOrderDualEquiv_symm_single, hof0]
    module
  · have hne : OrderDual.toDual (w j) ≠ OrderDual.toDual (w k) := by simpa using hgt.ne'
    have hlt' : OrderDual.toDual (w j) < OrderDual.toDual (w k) := by simpa using hgt
    have hnlt : ¬ (w j < w k) := hgt.not_gt
    simp only [hne, hlt', hgt.ne', hnlt, ↓reduceIte, hswap, jimboOrderDualEquiv_symm_single, hof]
    module

/-- Conjugating the adjacent crossing unit `jimboUnit q⁻¹ i` over $\iota^{\mathrm{op}}$ by
`jimboOrderDualEquiv` produces the inverse unit `(jimboUnit q i)⁻¹` over $\iota$. -/
theorem jimboOrderDualEquiv_conj_jimboUnit (q : Rˣ) (i : Fin (n - 1)) :
    (jimboOrderDualEquiv R ι n).symm.toLinearMap ∘ₗ
        (jimboUnit (ι := ιᵒᵈ) q⁻¹ i : Module.End R ((Fin n → ιᵒᵈ) →₀ R)) ∘ₗ
        (jimboOrderDualEquiv R ι n).toLinearMap =
      (((jimboUnit (ι := ι) q i)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R)) := by
  rw [jimboUnit_val, jimboUnit_inv_val]
  exact jimboOrderDualEquiv_conj_jimboGenerator_inv q
    (BraidGroup.strand i) (BraidGroup.strandSucc i)

/-- Reversing the colour order and inverting $q \mapsto q^{-1}$ conjugates the Jimbo braid
representation into the action of the mirrored braid `BraidGroup.mirror b`. -/
theorem jimboOrderDualEquiv_conj_jimbo_inv (q : Rˣ) (b : BraidGroup n) :
    (jimboOrderDualEquiv R ι n).symm.toLinearMap ∘ₗ
        (jimbo ιᵒᵈ q⁻¹ b : Module.End R ((Fin n → ιᵒᵈ) →₀ R)) ∘ₗ
        (jimboOrderDualEquiv R ι n).toLinearMap =
      (jimbo ι q (BraidGroup.mirror b) : Module.End R ((Fin n → ι) →₀ R)) := by
  let Φ : Module.End R ((Fin n → ιᵒᵈ) →₀ R) ≃ₐ[R] Module.End R ((Fin n → ι) →₀ R) :=
    LinearEquiv.conjAlgEquiv R (jimboOrderDualEquiv R ι n).symm
  have hΦ (f : Module.End R ((Fin n → ιᵒᵈ) →₀ R)) :
      Φ f = (jimboOrderDualEquiv R ι n).symm.toLinearMap ∘ₗ f ∘ₗ
        (jimboOrderDualEquiv R ι n).toLinearMap :=
    LinearEquiv.conjAlgEquiv_apply (jimboOrderDualEquiv R ι n).symm f
  have hhom : (Units.map Φ.toAlgHom.toMonoidHom).comp (jimbo ιᵒᵈ q⁻¹) =
      (jimbo ι q).comp BraidGroup.mirror := by
    refine BraidGroup.hom_ext fun i ↦ Units.ext ?_
    simp only [MonoidHom.comp_apply, Units.coe_map, jimbo_sigma, BraidGroup.mirror_sigma, map_inv]
    change Φ (jimboUnit (ι := ιᵒᵈ) q⁻¹ i : Module.End R ((Fin n → ιᵒᵈ) →₀ R)) = _
    rw [hΦ]
    exact jimboOrderDualEquiv_conj_jimboUnit (ι := ι) q i
  have hb := congrArg Units.val (DFunLike.congr_fun hhom b)
  simp only [MonoidHom.comp_apply, Units.coe_map] at hb
  change Φ (jimbo ιᵒᵈ q⁻¹ b : Module.End R ((Fin n → ιᵒᵈ) →₀ R)) = _ at hb
  rwa [hΦ] at hb

/-- Vector-application form of `jimboOrderDualEquiv_conj_jimbo_inv`: transporting a word vector to
$\iota^{\mathrm{op}}$, acting by `b` at $q^{-1}$, and transporting back agrees with acting by
`BraidGroup.mirror b` at $q$. -/
theorem jimboOrderDualEquiv_symm_jimbo_inv_apply (q : Rˣ) (b : BraidGroup n)
    (v : (Fin n → ι) →₀ R) :
    (jimboOrderDualEquiv R ι n).symm
        ((jimbo ιᵒᵈ q⁻¹ b : Module.End R ((Fin n → ιᵒᵈ) →₀ R))
          (jimboOrderDualEquiv R ι n v)) =
      (jimbo ι q (BraidGroup.mirror b) : Module.End R ((Fin n → ι) →₀ R)) v :=
  DFunLike.congr_fun (jimboOrderDualEquiv_conj_jimbo_inv q b) v

end OrderDualMirror

section ChargeConjMirror

/-- Charge conjugation on `Fin N` sends the enhancement weight of colour `a` at parameter $q$ to
the enhancement weight of `a` at parameter $q^{-1}$. -/
@[simp, grind =]
theorem jimboWeight_rev {R : Type*} [Monoid R] {N : ℕ} (q : Rˣ) (a : Fin N) :
    jimboWeight q a.rev = jimboWeight q⁻¹ a := by
  rw [jimboWeight_def, jimboWeight_def, Fin.val_rev, inv_zpow, ← zpow_neg]
  congr 2
  have ha := a.isLt
  omega

/-- The quantum dimension $\delta_N(q) = \sum_{a = 0}^{N - 1} \mu_q(a)$ is invariant under
$q \mapsto q^{-1}$. -/
@[simp]
theorem sum_jimboWeight_inv {R : Type*} [AddCommMonoid R] [Monoid R] {N : ℕ} (q : Rˣ) :
    (∑ a : Fin N, jimboWeight q⁻¹ a) = ∑ a : Fin N, jimboWeight q a := by
  simp_rw [← jimboWeight_rev]
  exact Equiv.sum_comp Fin.revPerm fun a ↦ jimboWeight q a

/-- Conjugating Turaev's diagonal enhancement at parameter $q^{-1}$ by `jimboChargeConj` recovers
the diagonal enhancement at parameter $q$. -/
theorem jimboChargeConj_conj_jimboEnhancement {R : Type*} [CommSemiring R] {N n : ℕ} (q : Rˣ) :
    (jimboChargeConj R N n).toLinearMap ∘ₗ
        jimboEnhancement (N := N) (n := n) q⁻¹ ∘ₗ
        (jimboChargeConj R N n).symm.toLinearMap =
      jimboEnhancement q := by
  ext w : 2; simp [Function.comp_def]

/-- Conjugating the $N$-colour Jimbo action of `b` at parameter $q^{-1}$ by `jimboChargeConj`
yields the $N$-colour Jimbo action of `BraidGroup.mirror b` at parameter $q$. -/
theorem jimboChargeConj_conj_jimbo_inv {R : Type*} [CommRing R] {N n : ℕ} (q : Rˣ)
    (b : BraidGroup n) :
    (jimboChargeConj R N n).toLinearMap ∘ₗ
        (jimbo (Fin N) q⁻¹ b : Module.End R ((Fin n → Fin N) →₀ R)) ∘ₗ
        (jimboChargeConj R N n).symm.toLinearMap =
      (jimbo (Fin N) q (BraidGroup.mirror b) : Module.End R ((Fin n → Fin N) →₀ R)) := by
  have hgen (j k : Fin n) :
      (jimboChargeConj R N n).toLinearMap ∘ₗ jimboGenerator (ι := Fin N) q⁻¹ j k ∘ₗ
          (jimboChargeConj R N n).symm.toLinearMap =
        jimboGenerator (ι := Fin N) q j k + (((q⁻¹ : Rˣ) : R) - q) • 1 := by
    ext w : 2
    simp only [jimboChargeConj_symm, LinearMap.coe_comp, Function.comp_apply, Finsupp.lsingle_apply,
      LinearEquiv.coe_coe, jimboChargeConj_single, jimboGenerator_single_one,
      LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self]
    have hswap : (Fin.rev ∘ w) ∘ Equiv.swap j k = Fin.rev ∘ (w ∘ Equiv.swap j k) := rfl
    have hrev : Fin.rev ∘ (Fin.rev ∘ (w ∘ Equiv.swap j k)) = w ∘ Equiv.swap j k := by
      funext x; simp
    have hrev0 : Fin.rev ∘ (Fin.rev ∘ w) = w := by funext x; simp
    rcases lt_trichotomy (w j) (w k) with hlt | heq | hgt
    · have hne : (w j).rev ≠ (w k).rev := Fin.rev_injective.ne hlt.ne
      have hnlt : ¬ ((w j).rev < (w k).rev) := by simpa using hlt.le
      simp only [hne, hnlt, hlt.ne, hlt, ↓reduceIte, hswap, inv_inv, map_add, map_smul,
        jimboChargeConj_single, hrev, hrev0]
    · simp only [heq, ↓reduceIte, map_smul, jimboChargeConj_single, hrev0]; module
    · have hne : (w j).rev ≠ (w k).rev := Fin.rev_injective.ne hgt.ne'
      have hlt' : (w j).rev < (w k).rev := by simpa using hgt
      simp only [hne, hlt', hgt.ne', hgt.not_gt, ↓reduceIte, hswap, jimboChargeConj_single, hrev]
      module
  let Φ : Module.End R ((Fin n → Fin N) →₀ R) ≃ₐ[R] Module.End R ((Fin n → Fin N) →₀ R) :=
    LinearEquiv.conjAlgEquiv R (jimboChargeConj R N n)
  have hΦ (f : Module.End R ((Fin n → Fin N) →₀ R)) :
      Φ f = (jimboChargeConj R N n).toLinearMap ∘ₗ f ∘ₗ (jimboChargeConj R N n).symm.toLinearMap :=
    LinearEquiv.conjAlgEquiv_apply (jimboChargeConj R N n) f
  have hhom : (Units.map Φ.toAlgHom.toMonoidHom).comp (jimbo (Fin N) q⁻¹) =
      (jimbo (Fin N) q).comp BraidGroup.mirror := by
    refine BraidGroup.hom_ext fun i ↦ Units.ext ?_
    simp only [MonoidHom.comp_apply, Units.coe_map, jimbo_sigma, BraidGroup.mirror_sigma,
      map_inv, jimboUnit_val, jimboUnit_inv_val]
    change Φ (jimboGenerator (ι := Fin N) q⁻¹
      (BraidGroup.strand i) (BraidGroup.strandSucc i)) = _
    rw [hΦ]; exact hgen (BraidGroup.strand i) (BraidGroup.strandSucc i)
  have hb := congrArg Units.val (DFunLike.congr_fun hhom b)
  simp only [MonoidHom.comp_apply, Units.coe_map] at hb
  change Φ (jimbo (Fin N) q⁻¹ b : Module.End R ((Fin n → Fin N) →₀ R)) = _ at hb
  rwa [hΦ] at hb

/-- Mirroring a braid replaces $q$ by $q^{-1}$ in Turaev's weighted Jimbo trace. -/
@[simp]
theorem jimboWeightedTrace_mirror {R : Type*} [CommRing R] {N n : ℕ} (q : Rˣ) (b : BraidGroup n) :
    jimboWeightedTrace (N := N) q (BraidGroup.mirror b) = jimboWeightedTrace (N := N) q⁻¹ b := by
  let Φ : Module.End R ((Fin n → Fin N) →₀ R) ≃ₐ[R] Module.End R ((Fin n → Fin N) →₀ R) :=
    LinearEquiv.conjAlgEquiv R (jimboChargeConj R N n)
  have hΦ (f : Module.End R ((Fin n → Fin N) →₀ R)) :
      Φ f = (jimboChargeConj R N n).toLinearMap ∘ₗ f ∘ₗ (jimboChargeConj R N n).symm.toLinearMap :=
    LinearEquiv.conjAlgEquiv_apply (jimboChargeConj R N n) f
  have hmul :
      (jimbo (Fin N) q (BraidGroup.mirror b) : Module.End R ((Fin n → Fin N) →₀ R)) *
          jimboEnhancement q =
        (jimboChargeConj R N n).conj
          ((jimbo (Fin N) q⁻¹ b : Module.End R ((Fin n → Fin N) →₀ R)) * jimboEnhancement q⁻¹) := by
    have h₁ : (jimbo (Fin N) q (BraidGroup.mirror b) : Module.End R ((Fin n → Fin N) →₀ R)) =
        Φ (jimbo (Fin N) q⁻¹ b : Module.End R ((Fin n → Fin N) →₀ R)) := by
      rw [hΦ]; exact (jimboChargeConj_conj_jimbo_inv q b).symm
    have h₂ : jimboEnhancement (N := N) (n := n) q = Φ (jimboEnhancement q⁻¹) := by
      rw [hΦ]; exact (jimboChargeConj_conj_jimboEnhancement (R := R) (N := N) (n := n) q).symm
    rw [h₁, h₂, ← map_mul Φ]; rfl
  rw [jimboWeightedTrace_def, jimboWeightedTrace_def, hmul, LinearMap.trace_conj']

end ChargeConjMirror

end KnotTheory

namespace MarkovBraid

open TauCeti TauCeti.MarkovBraid TauCeti.KnotTheory PaperLib.KnotTheory

/-- Mirror duality for the writhe-normalized $\mathfrak{sl}_N$ Jimbo trace:
$\mathrm{tr}_N^{\mathrm{norm}}(\overline{\beta}; q) = \mathrm{tr}_N^{\mathrm{norm}}(\beta; q^{-1})$
over any commutative ring $R$. -/
@[simp]
theorem jimboTrace_mirror {R : Type*} [CommRing R] {N : ℕ} (β : MarkovBraid) (q : Rˣ) :
    β.mirror.jimboTrace (N := N) q = β.jimboTrace (N := N) q⁻¹ := by
  rcases β with ⟨n, b⟩
  rw [mirror_mk, jimboTrace_def, jimboTrace_def]
  simp only [BraidGroup.exponentSum_mirror, toAdd_inv, neg_neg, jimboWeightedTrace_mirror]
  congr 2; rw [inv_pow, inv_zpow, zpow_neg, inv_inv]

/-- Mirror duality for the reduced $\mathfrak{sl}_N$ Jimbo trace over any field $K$:
$\widetilde{\mathrm{tr}}_N(\overline{\beta}; q) = \widetilde{\mathrm{tr}}_N(\beta; q^{-1})$
unconditionally (even when the quantum dimension $\delta_N(q)$ vanishes). -/
@[simp]
theorem jimboReducedTrace_mirror {K : Type*} [Field K] {N : ℕ} (β : MarkovBraid) (q : Kˣ) :
    β.mirror.jimboReducedTrace (N := N) q = β.jimboReducedTrace (N := N) q⁻¹ := by
  rw [jimboReducedTrace_def, jimboReducedTrace_def, jimboTrace_mirror, sum_jimboWeight_inv]

/-- The writhe-normalized $\mathfrak{sl}_N$ Jimbo trace of an amphicheiral Markov braid is
invariant under $q \mapsto q^{-1}$. -/
theorem IsAmphicheiral.jimboTrace_inv {R : Type*} [CommRing R] {N : ℕ} {β : MarkovBraid}
    (h : β.IsAmphicheiral) (q : Rˣ) :
    β.jimboTrace (N := N) q⁻¹ = β.jimboTrace (N := N) q := by
  rw [← jimboTrace_mirror, ((isAmphicheiral_iff β).mp h).symm.jimboTrace_eq q]

/-- The reduced $\mathfrak{sl}_N$ Jimbo trace of an amphicheiral Markov braid is invariant under
$q \mapsto q^{-1}$ over any field $K$. -/
theorem IsAmphicheiral.jimboReducedTrace_inv {K : Type*} [Field K] {N : ℕ} {β : MarkovBraid}
    (h : β.IsAmphicheiral) (q : Kˣ) :
    β.jimboReducedTrace (N := N) q⁻¹ = β.jimboReducedTrace (N := N) q := by
  rw [← jimboReducedTrace_mirror, ((isAmphicheiral_iff β).mp h).symm.jimboReducedTrace_eq q]

end MarkovBraid
/-! ### Word-basis transpose symmetry and orientation-reversal invariance -/

namespace KnotTheory

open TauCeti TauCeti.KnotTheory

section ReverseSymmetry

variable {R : Type*} [CommRing R] {ι : Type*} [LinearOrder ι] {n : ℕ}

/-- Every Jimbo $R$-matrix `jimboGenerator q j k` is symmetric in the canonical word basis over any
linearly ordered colour set $\iota$ (without assuming $\iota$ finite). -/
theorem jimboGenerator_single_apply_comm (q : Rˣ) (j k : Fin n) (w u : Fin n → ι) :
    (jimboGenerator (ι := ι) q j k (single w 1)) u =
      (jimboGenerator (ι := ι) q j k (single u 1)) w := by
  classical
  by_cases hwu : w = u
  · subst hwu; rfl
  · by_cases hjk : j = k
    · subst hjk; simp [jimboGenerator_single_one, hwu, Ne.symm hwu]
    · by_cases huw : u = w ∘ Equiv.swap j k
      · have hwne : w j ≠ w k := fun heq ↦ hwu <| by
          rw [huw, Equiv.comp_swap_eq_update, heq, update_eq_self, ← heq, update_eq_self]
        have hwu_swap : w = u ∘ Equiv.swap j k := by funext x; simp [huw]
        have huj : u j = w k := by rw [huw, comp_apply, Equiv.swap_apply_left]
        have huk : u k = w j := by rw [huw, comp_apply, Equiv.swap_apply_right]
        rcases lt_or_gt_of_ne hwne with hlt | hgt
        · have hunlt : ¬ (u j < u k) := by rw [huj, huk]; exact hlt.not_gt
          have hune : u j ≠ u k := by rw [huj, huk]; exact hlt.ne'
          rw [jimboGenerator_single_one, jimboGenerator_single_one]
          simp [hlt.ne, hlt, hune, hunlt, ← huw, ← hwu_swap, Ne.symm hwu]
        · have hult : u j < u k := by rw [huj, huk]; exact hgt
          rw [jimboGenerator_single_one, jimboGenerator_single_one]
          simp [hgt.ne', hgt.not_gt, hult.ne, hult, ← huw, ← hwu_swap, hwu]
      · have hwu_swap : w ≠ u ∘ Equiv.swap j k := fun h ↦ huw (by funext x; simp [h])
        rw [jimboGenerator_single_one, jimboGenerator_single_one]
        split_ifs <;> simp [hwu, Ne.symm hwu, Ne.symm huw, Ne.symm hwu_swap]

private def IsTransposeDual (f g : Module.End R ((Fin n → ι) →₀ R)) : Prop :=
  ∀ w u : Fin n → ι, (f (single w 1)) u = (g (single u 1)) w

private theorem isTransposeDual_one :
    IsTransposeDual (1 : Module.End R ((Fin n → ι) →₀ R)) 1 := by
  intro w u
  classical
  simp [single_apply, eq_comm]

private theorem isTransposeDual_jimboGenerator (q : Rˣ) (j k : Fin n) :
    IsTransposeDual (jimboGenerator (ι := ι) q j k) (jimboGenerator (ι := ι) q j k) :=
  jimboGenerator_single_apply_comm q j k

private theorem isTransposeDual_jimboUnit_inv (q : Rˣ) (i : Fin (n - 1)) :
    IsTransposeDual
      ((((jimboUnit (ι := ι) q i)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R)))
      ((((jimboUnit (ι := ι) q i)⁻¹ : (Module.End R ((Fin n → ι) →₀ R))ˣ) :
        Module.End R ((Fin n → ι) →₀ R))) := by
  intro w u
  classical
  rw [jimboUnit_inv_val]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, jimboGenerator_single_apply_comm]
  simp [single_apply, eq_comm]

private theorem isTransposeDual_mul {f₁ g₁ f₂ g₂ : Module.End R ((Fin n → ι) →₀ R)}
    (h₁ : IsTransposeDual f₁ g₁) (h₂ : IsTransposeDual f₂ g₂) :
    IsTransposeDual (f₂ * f₁) (g₁ * g₂) := by
  intro w u
  classical
  have hsum_apply (S : Finset (Fin n → ι)) (h : (Fin n → ι) → ((Fin n → ι) →₀ R))
      (y : Fin n → ι) : (∑ v ∈ S, h v) y = ∑ v ∈ S, h v y := by simp
  have hexp (A B : Module.End R ((Fin n → ι) →₀ R)) (x y : Fin n → ι)
      (S : Finset (Fin n → ι)) (hS : (B (single x 1)).support ⊆ S) :
      ((A * B) (single x 1)) y = ∑ v ∈ S, (B (single x 1)) v * (A (single v 1)) y := by
    rw [mul_apply_eq_comp]
    conv_lhs => rw [← Finsupp.sum_single (B (single x 1))]
    rw [Finsupp.sum_of_support_subset _ hS _ (fun v _ ↦ by simp), map_sum, hsum_apply]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← Finsupp.smul_single_one v ((B (single x 1)) v), map_smul, Finsupp.smul_apply, smul_eq_mul]
  let S := (f₁ (single w 1)).support ∪ (g₂ (single u 1)).support
  rw [hexp f₂ f₁ w u S Finset.subset_union_left, hexp g₁ g₂ u w S Finset.subset_union_right]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [h₁ w v, h₂ v u, mul_comm]

/-- Braid reversal acts as matrix transposition in the canonical word basis of the Jimbo
representation over any linearly ordered alphabet $\iota$ (without finiteness assumptions on
$\iota$). -/
theorem jimbo_reverse_single_apply (q : Rˣ) (b : BraidGroup n) (w u : Fin n → ι) :
    ((jimbo ι q (BraidGroup.reverse b) : Module.End R ((Fin n → ι) →₀ R)) (single w 1)) u =
      ((jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) (single u 1)) w := by
  suffices h : IsTransposeDual
      (jimbo ι q (BraidGroup.reverse b) : Module.End R ((Fin n → ι) →₀ R))
      (jimbo ι q b : Module.End R ((Fin n → ι) →₀ R)) ∧
    IsTransposeDual
      (jimbo ι q (BraidGroup.reverse b⁻¹) : Module.End R ((Fin n → ι) →₀ R))
      (jimbo ι q b⁻¹ : Module.End R ((Fin n → ι) →₀ R)) from h.1 w u
  induction b using BraidGroup.sigma_induction_on with
  | sigma i =>
    refine ⟨?_, ?_⟩
    · rw [BraidGroup.reverse_sigma, jimbo_sigma, jimboUnit_val]
      exact isTransposeDual_jimboGenerator q _ _
    · rw [BraidGroup.reverse_inv, BraidGroup.reverse_sigma, map_inv, jimbo_sigma]
      exact isTransposeDual_jimboUnit_inv q i
  | one => refine ⟨?_, ?_⟩ <;> simp [isTransposeDual_one]
  | mul b₁ b₂ hb₁ hb₂ =>
    refine ⟨?_, ?_⟩
    · rw [BraidGroup.reverse_mul, map_mul, map_mul, Units.val_mul, Units.val_mul]
      exact isTransposeDual_mul hb₁.1 hb₂.1
    · rw [mul_inv_rev, BraidGroup.reverse_mul, map_mul, map_mul, Units.val_mul, Units.val_mul]
      exact isTransposeDual_mul hb₂.2 hb₁.2
  | inv b hb => simpa only [inv_inv] using hb.symm

end ReverseSymmetry

/-- Reversing a braid preserves Turaev's weighted Jimbo trace. -/
@[simp]
theorem jimboWeightedTrace_reverse {R : Type*} [CommRing R] {N n : ℕ} (q : Rˣ) (b : BraidGroup n) :
    jimboWeightedTrace (N := N) q (BraidGroup.reverse b) = jimboWeightedTrace (N := N) q b := by
  rw [jimboWeightedTrace_eq_sum, jimboWeightedTrace_eq_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by rw [jimbo_reverse_single_apply]

end KnotTheory

namespace MarkovBraid

open TauCeti TauCeti.MarkovBraid TauCeti.KnotTheory PaperLib.KnotTheory

/-- Reversing a Markov braid preserves its writhe-normalized $\mathfrak{sl}_N$ Jimbo trace. -/
@[simp]
theorem jimboTrace_reverse {R : Type*} [CommRing R] {N : ℕ} (β : MarkovBraid) (q : Rˣ) :
    β.reverse.jimboTrace (N := N) q = β.jimboTrace (N := N) q := by
  rcases β with ⟨n, b⟩
  rw [reverse_mk, jimboTrace_def, jimboTrace_def]
  simp only [BraidGroup.exponentSum_reverse, jimboWeightedTrace_reverse]

/-- Reversing a Markov braid preserves its reduced $\mathfrak{sl}_N$ Jimbo trace over any field
$K$. -/
@[simp]
theorem jimboReducedTrace_reverse {K : Type*} [Field K] {N : ℕ} (β : MarkovBraid) (q : Kˣ) :
    β.reverse.jimboReducedTrace (N := N) q = β.jimboReducedTrace (N := N) q := by
  rw [jimboReducedTrace_def, jimboReducedTrace_def, jimboTrace_reverse]

end MarkovBraid
/-! ### Parameter-negation parity law and classical $q = 1$ specialization -/

namespace KnotTheory

open TauCeti TauCeti.KnotTheory

/-- Negating the quantum parameter $q \mapsto -q$ multiplies every $N$-colour enhancement weight by
$(-1)^{N + 1}$. -/
theorem jimboWeight_neg {R : Type*} [Ring R] {N : ℕ} (q : Rˣ) (a : Fin N) :
    jimboWeight (-q) a = (-1 : R) ^ (N + 1) * jimboWeight q a := by
  have hzpow : ((-q : Rˣ) ^ ((N : ℤ) - 1 - 2 * (a : ℕ)) : Rˣ) =
      (-1 : Rˣ) ^ (N + 1) * q ^ ((N : ℤ) - 1 - 2 * (a : ℕ)) := by
    have hcomm : Commute (-1 : Rˣ) q := Units.ext (by simp)
    rw [show (-q : Rˣ) = (-1 : Rˣ) * q by simp, hcomm.mul_zpow]
    congr 1
    have hexp : (N : ℤ) - 1 - 2 * (a : ℕ) = ((N + 1 : ℕ) : ℤ) + 2 * (-1 - (a : ℕ)) := by omega
    rw [hexp, zpow_add, zpow_natCast, zpow_mul, show (-1 : Rˣ) ^ (2 : ℤ) = 1 by ext; simp,
      one_zpow, mul_one]
  rw [jimboWeight_def, jimboWeight_def, hzpow, Units.val_mul,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- Negating the quantum parameter $q \mapsto -q$ multiplies the quantum dimension
$\delta_N(q) = \sum_{a = 0}^{N - 1} \mu_q(a)$ by $(-1)^{N + 1}$. -/
theorem sum_jimboWeight_neg {R : Type*} [Ring R] {N : ℕ} (q : Rˣ) :
    (∑ a : Fin N, jimboWeight (-q) a) = (-1 : R) ^ (N + 1) * ∑ a : Fin N, jimboWeight q a := by
  simp_rw [jimboWeight_neg, ← Finset.mul_sum]

/-- Bijection between functions from the cycle-orbit quotient of a permutation
$\pi \in \mathfrak{S}_n$ to $\alpha$ and strand colourings $w \colon \mathrm{Fin}\, n \to \alpha$
fixed under precomposition with $\pi^{-1}$. -/
def orbitColoringEquiv {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Quotient (Equiv.Perm.SameCycle.setoid π) → α) ≃ {w : Fin n → α // w ∘ ⇑π⁻¹ = w} where
  toFun f :=
    ⟨f ∘ Quotient.mk (Equiv.Perm.SameCycle.setoid π), by
      funext x
      change f (Quotient.mk (Equiv.Perm.SameCycle.setoid π) (π⁻¹ x)) =
        f (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x)
      exact congrArg f (Quotient.sound ⟨1, by simp⟩)⟩
  invFun w :=
    Quotient.lift w.1 fun x y hxy ↦ by
      have hstep (z : Fin n) : w.1 (π z) = w.1 z := by simpa using (congrFun w.2 (π z)).symm
      have hzpow (k : ℤ) : ∀ z : Fin n, w.1 ((π ^ k) z) = w.1 z := by
        induction k using Int.induction_on with
        | zero => intro z; simp
        | succ k ih => intro z; rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, ih (π z), hstep]
        | pred k ih =>
          intro z
          have hinv : w.1 (π⁻¹ z) = w.1 z := congrFun w.2 z
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, ih (π⁻¹ z), hinv]
      obtain ⟨k, rfl⟩ := hxy
      exact (hzpow k x).symm
  left_inv f := by funext q; induction q using Quotient.ind; rfl
  right_inv w := by ext x; rfl

/-- Defining formula for `orbitColoringEquiv` by precomposing with the orbit quotient map. -/
theorem orbitColoringEquiv_def {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Quotient (Equiv.Perm.SameCycle.setoid π) → α) :
    (orbitColoringEquiv π f : Fin n → α) = f ∘ Quotient.mk (Equiv.Perm.SameCycle.setoid π) := (rfl)

/-- Forward evaluation of `orbitColoringEquiv π f` at strand `x`. -/
@[simp, grind =]
theorem orbitColoringEquiv_apply {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin n))
    (f : Quotient (Equiv.Perm.SameCycle.setoid π) → α) (x : Fin n) :
    (orbitColoringEquiv π f : Fin n → α) x = f (Quotient.mk _ x) := (rfl)

/-- Inverse evaluation of `(orbitColoringEquiv π).symm w` on the cycle orbit of `x`. -/
@[simp, grind =]
theorem orbitColoringEquiv_symm_apply {α : Type*} {n : ℕ} (π : Equiv.Perm (Fin n))
    (w : {w : Fin n → α // w ∘ ⇑π⁻¹ = w}) (x : Fin n) :
    (orbitColoringEquiv π).symm w (Quotient.mk _ x) = w.1 x := (rfl)

/-- The number of $N$-colourings of `Fin n` satisfying $w \circ \pi^{-1} = w$ equals
$N^{\mathrm{orb}(\pi)}$, where `orbitCount π` is the number of cycles (including fixed points) of
$\pi$. -/
theorem card_fixed_colorings_eq_pow_orbitCount (N : ℕ) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (Finset.univ.filter fun w : Fin n → Fin N ↦ w ∘ ⇑π⁻¹ = w).card = N ^ orbitCount π := by
  classical
  rw [Finset.card_filter, Finset.sum_boole, Nat.cast_id, ← Fintype.card_subtype,
    Fintype.card_congr (orbitColoringEquiv π).symm, Fintype.card_fun, Fintype.card_fin,
    orbitCount_def, Nat.card_eq_fintype_card]

/-- At $q = 1$, Turaev's weighted Jimbo trace evaluates to $N^{\mathrm{orb}(\pi_b)} \cdot 1_R$,
where $\pi_b$ is the strand permutation underlying $b$. -/
theorem jimboWeightedTrace_one_eq_pow_orbitCount {R : Type*} [CommRing R] {N n : ℕ}
    (b : BraidGroup n) :
    jimboWeightedTrace (N := N) (1 : Rˣ) b =
      (N : R) ^ orbitCount (BraidGroup.permHom n b) := by
  rw [jimboWeightedTrace_one_parameter, card_fixed_colorings_eq_pow_orbitCount, Nat.cast_pow]

end KnotTheory

namespace MarkovBraid

open TauCeti TauCeti.MarkovBraid TauCeti.KnotTheory PaperLib.KnotTheory BraidGroup

/-- Parameter-negation parity law for the writhe-normalized $\mathfrak{sl}_N$ Jimbo trace:
substituting $q \mapsto -q$ multiplies `β.jimboTrace` by $(-1)^{(N + 1) c(\beta)}$. -/
theorem jimboTrace_neg {R : Type*} [CommRing R] {N : ℕ} (β : MarkovBraid) (q : Rˣ) :
    β.jimboTrace (N := N) (-q) =
      (-1 : R) ^ ((N + 1) * β.componentCount) * β.jimboTrace (N := N) q := by
  have hneg_unit : ((-q : Rˣ) ^ N : Rˣ) = (-1 : Rˣ) ^ N * q ^ N := by
    rw [show (-q : Rˣ) = (-1 : Rˣ) * q by simp, mul_pow]
  have hneg_inv_unit : (((-q : Rˣ)⁻¹) ^ N : Rˣ) = (-1 : Rˣ) ^ N * (q⁻¹) ^ N := by
    rw [show (-q : Rˣ)⁻¹ = (-1 : Rˣ) * q⁻¹ by ext; simp, mul_pow]
  have hstrand_trace (u : Rˣ) (m : ℕ) (b : BraidGroup (m + 1)) :
      jimboTrace (N := N) ⟨m + 1, strandIncl b⟩ u =
        (∑ a : Fin N, jimboWeight u a) * jimboTrace (N := N) ⟨m, b⟩ u := by
    rw [jimboTrace_def, jimboTrace_def]
    simp only [exponentSum_strandIncl, jimboWeightedTrace_strandIncl]; ring
  have hF_eq_G := eq_of_skein (R := R) (M := R) (q ^ N) ((q : R) - ↑(q⁻¹))
    (∑ a : Fin N, jimboWeight q a)
    (F := fun γ ↦ (-1 : R) ^ ((N + 1) * γ.componentCount) * γ.jimboTrace (N := N) (-q))
    (G := fun γ ↦ γ.jimboTrace (N := N) q)
    (fun _ _ h ↦ by rw [h.componentCount_eq, h.jimboTrace_eq])
    (fun _ _ h ↦ h.jimboTrace_eq q)
    (fun m c i ↦ ?_) (fun m c i ↦ ?_) (fun m b ↦ ?_) (fun m b ↦ ?_) ?_
  · have hβ := congrFun hF_eq_G β
    have hsq : (-1 : R) ^ ((N + 1) * β.componentCount) *
        (-1 : R) ^ ((N + 1) * β.componentCount) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination (-1 : R) ^ ((N + 1) * β.componentCount) * hβ -
      β.jimboTrace (N := N) (-q) * hsq
  · have hs := jimboTrace_skein (N := N) (-q) (1 : BraidGroup (m + 1)) c i
    have hinv_neg : ((↑((-q : Rˣ)⁻¹) : R)) = -↑(q⁻¹) := by
      rw [show (-q : Rˣ)⁻¹ = -(q⁻¹) by ext; simp, Units.val_neg]
    simp only [one_mul, hneg_unit, hneg_inv_unit, hinv_neg, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs
    simp only [smul_eq_mul, Units.val_pow_eq_pow_val,
      ← componentCount_sigma_mul_eq_sigma_inv_mul c i]
    have hcpos₁ : 1 ≤ componentCount ⟨m, c⟩ := componentCount_pos ⟨m, c⟩
    have hcpos₂ : 1 ≤ componentCount ⟨m, sigma (n := m + 1) i * c⟩ :=
      componentCount_pos ⟨m, sigma (n := m + 1) i * c⟩
    have hpar_one : (-1 : R) ^ componentCount ⟨m, sigma (n := m + 1) i * c⟩ =
        -((-1 : R) ^ componentCount ⟨m, c⟩) := by
      have hsub := neg_one_pow_componentCount_sigma_mul_sub_one (R := R) c i
      rw [show componentCount ⟨m, sigma (n := m + 1) i * c⟩ =
            (componentCount ⟨m, sigma (n := m + 1) i * c⟩ - 1) + 1 by omega,
        show componentCount ⟨m, c⟩ = (componentCount ⟨m, c⟩ - 1) + 1 by omega,
        pow_succ, pow_succ, hsub, neg_mul]
    have hpar : (-1 : R) ^ ((N + 1) * componentCount ⟨m, sigma (n := m + 1) i * c⟩) =
        (-1 : R) ^ (N + 1) * (-1 : R) ^ ((N + 1) * componentCount ⟨m, c⟩) := by
      rw [mul_comm (N + 1), pow_mul, hpar_one,
        show -((-1 : R) ^ componentCount ⟨m, c⟩) =
          (-1 : R) * (-1 : R) ^ componentCount ⟨m, c⟩ by ring,
        mul_pow, ← pow_mul, mul_comm _ (N + 1)]
    have hN2 : (-1 : R) ^ N * (-1 : R) ^ N = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    have hN_sign : (-1 : R) ^ N * (-1 : R) ^ (N + 1) = -1 := by
      rw [pow_succ, ← mul_assoc, hN2, one_mul]
    calc
      (q : R) ^ N * ((-1 : R) ^ ((N + 1) * componentCount ⟨m, sigma (n := m + 1) i * c⟩) *
            jimboTrace (N := N) ⟨m, sigma (n := m + 1) i * c⟩ (-q)) -
          (↑(q⁻¹) : R) ^ N * ((-1 : R) ^ ((N + 1) * componentCount ⟨m, sigma (n := m + 1) i * c⟩) *
            jimboTrace (N := N) ⟨m, (sigma (n := m + 1) i)⁻¹ * c⟩ (-q))
        = (-1 : R) ^ ((N + 1) * componentCount ⟨m, sigma (n := m + 1) i * c⟩) * (-1 : R) ^ N *
            ((-1 : R) ^ N * (q : R) ^ N * jimboTrace (N := N) ⟨m, sigma (n := m + 1) i * c⟩ (-q) -
              (-1 : R) ^ N * (↑(q⁻¹) : R) ^ N *
                jimboTrace (N := N) ⟨m, (sigma (n := m + 1) i)⁻¹ * c⟩ (-q)) := by
          linear_combination
            ((-1 : R) ^ ((N + 1) * componentCount ⟨m, sigma (n := m + 1) i * c⟩) *
              ((q : R) ^ N * jimboTrace (N := N) ⟨m, sigma (n := m + 1) i * c⟩ (-q) -
                (↑(q⁻¹) : R) ^ N * jimboTrace (N := N) ⟨m, (sigma (n := m + 1) i)⁻¹ * c⟩ (-q))) *
              hN2.symm
      _ = (-1 : R) ^ ((N + 1) * componentCount ⟨m, sigma (n := m + 1) i * c⟩) * (-1 : R) ^ N *
            ((-(q : R) - -↑(q⁻¹)) * jimboTrace (N := N) ⟨m, c⟩ (-q)) := by rw [hs]
      _ = ((q : R) - ↑(q⁻¹)) * ((-1 : R) ^ ((N + 1) * componentCount ⟨m, c⟩) *
            jimboTrace (N := N) ⟨m, c⟩ (-q)) := by
          rw [hpar]
          linear_combination
            -((q : R) - ↑(q⁻¹)) * (-1 : R) ^ ((N + 1) * componentCount ⟨m, c⟩) *
              jimboTrace (N := N) ⟨m, c⟩ (-q) * hN_sign
  · simpa only [smul_eq_mul, inv_pow, one_mul] using
      jimboTrace_skein (N := N) q (1 : BraidGroup (m + 1)) c i
  · rw [componentCount_strandIncl, hstrand_trace (-q) m b, sum_jimboWeight_neg, smul_eq_mul,
      mul_add, mul_one, pow_add]
    have hsq : (-1 : R) ^ (N + 1) * (-1 : R) ^ (N + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    linear_combination
      (∑ a : Fin N, jimboWeight q a) * (-1 : R) ^ ((N + 1) * componentCount ⟨m, b⟩) *
        jimboTrace (N := N) ⟨m, b⟩ (-q) * hsq
  · simpa only [smul_eq_mul] using hstrand_trace q m b
  · simp only [componentCount_one, zero_add, mul_one, jimboTrace_one, pow_one, sum_jimboWeight_neg]
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]

/-- Parameter-negation parity law for the reduced $\mathfrak{sl}_N$ Jimbo trace over any field $K$:
substituting $q \mapsto -q$ multiplies `β.jimboReducedTrace` by $(-1)^{(N + 1)(c(\beta) - 1)}$
unconditionally (including when the quantum dimension $\delta_N(q)$ vanishes). -/
theorem jimboReducedTrace_neg {K : Type*} [Field K] {N : ℕ} (β : MarkovBraid) (q : Kˣ) :
    β.jimboReducedTrace (N := N) (-q) =
      (-1 : K) ^ ((N + 1) * (β.componentCount - 1)) * β.jimboReducedTrace (N := N) q := by
  rw [jimboReducedTrace_def, jimboReducedTrace_def, jimboTrace_neg, sum_jimboWeight_neg]
  have hcpos : 1 ≤ β.componentCount := componentCount_pos β
  have hsplit : (N + 1) * β.componentCount = (N + 1) * (β.componentCount - 1) + (N + 1) := by
    have hc : β.componentCount = (β.componentCount - 1) + 1 := by omega
    conv_lhs => rw [hc]
    ring
  have hsign_ne : (-1 : K) ^ (N + 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  have hnum :
      (-1 : K) ^ ((N + 1) * β.componentCount) * β.jimboTrace (N := N) q =
        (-1 : K) ^ (N + 1) *
          ((-1 : K) ^ ((N + 1) * (β.componentCount - 1)) * β.jimboTrace (N := N) q) := by
    rw [hsplit, pow_add]; ring
  rw [hnum, mul_div_mul_left _ _ hsign_ne, mul_div_assoc]

/-- For odd rank $N$, the writhe-normalized $\mathfrak{sl}_N$ Jimbo trace is invariant under
$q \mapsto -q$ for all links. -/
theorem jimboTrace_neg_of_odd {R : Type*} [CommRing R] {N : ℕ} (hN : Odd N) (β : MarkovBraid)
    (q : Rˣ) :
    β.jimboTrace (N := N) (-q) = β.jimboTrace (N := N) q := by
  obtain ⟨k, rfl⟩ := hN
  have heven : Even ((2 * k + 1 + 1) * β.componentCount) := ⟨(k + 1) * β.componentCount, by ring⟩
  rw [jimboTrace_neg, heven.neg_one_pow, one_mul]

/-- For odd rank $N$, the reduced $\mathfrak{sl}_N$ Jimbo trace is invariant under $q \mapsto -q$
for all links. -/
theorem jimboReducedTrace_neg_of_odd {K : Type*} [Field K] {N : ℕ} (hN : Odd N) (β : MarkovBraid)
    (q : Kˣ) :
    β.jimboReducedTrace (N := N) (-q) = β.jimboReducedTrace (N := N) q := by
  obtain ⟨k, rfl⟩ := hN
  have heven : Even ((2 * k + 1 + 1) * (β.componentCount - 1)) :=
    ⟨(k + 1) * (β.componentCount - 1), by ring⟩
  rw [jimboReducedTrace_neg, heven.neg_one_pow, one_mul]

/-- For even rank $N$, substituting $q \mapsto -q$ multiplies the reduced $\mathfrak{sl}_N$ Jimbo
trace by $(-1)^{c(\beta) - 1}$. -/
theorem jimboReducedTrace_neg_of_even {K : Type*} [Field K] {N : ℕ} (hN : Even N) (β : MarkovBraid)
    (q : Kˣ) :
    β.jimboReducedTrace (N := N) (-q) =
      (-1 : K) ^ (β.componentCount - 1) * β.jimboReducedTrace (N := N) q := by
  obtain ⟨k, rfl⟩ := hN
  have hexp : (k + k + 1) * (β.componentCount - 1) =
      (β.componentCount - 1) + 2 * (k * (β.componentCount - 1)) := by ring
  rw [jimboReducedTrace_neg, hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- Whenever a Markov braid $\beta$ has an odd number of closure components, its reduced
$\mathfrak{sl}_N$ Jimbo trace is invariant under $q \mapsto -q$ for every $N \in \mathbb{N}$. -/
theorem jimboReducedTrace_neg_of_odd_componentCount {K : Type*} [Field K] {N : ℕ} {β : MarkovBraid}
    (hβ : Odd β.componentCount) (q : Kˣ) :
    β.jimboReducedTrace (N := N) (-q) = β.jimboReducedTrace (N := N) q := by
  obtain ⟨m, hm⟩ := hβ
  have hsub : β.componentCount - 1 = 2 * m := by omega
  have heven : Even ((N + 1) * (β.componentCount - 1)) := by rw [hsub]; exact ⟨(N + 1) * m, by ring⟩
  rw [jimboReducedTrace_neg, heven.neg_one_pow, one_mul]

/-- For any Markov braid presenting a knot ($c(\beta) = 1$), the reduced $\mathfrak{sl}_N$ Jimbo
trace is invariant under $q \mapsto -q$ for every $N \in \mathbb{N}$. -/
theorem IsKnot.jimboReducedTrace_neg {K : Type*} [Field K] {N : ℕ} {β : MarkovBraid} (hβ : β.IsKnot)
    (q : Kˣ) :
    β.jimboReducedTrace (N := N) (-q) = β.jimboReducedTrace (N := N) q :=
  jimboReducedTrace_neg_of_odd_componentCount ((isKnot_iff β).mp hβ ▸ odd_one) q

/-- At $q = 1$, the writhe-normalized $\mathfrak{sl}_N$ Jimbo trace evaluates to $N^{c(\beta)}$
over any commutative ring $R$. -/
@[simp]
theorem jimboTrace_one_param {R : Type*} [CommRing R] {N : ℕ} (β : MarkovBraid) :
    β.jimboTrace (N := N) (1 : Rˣ) = (N : R) ^ β.componentCount := by
  rw [jimboTrace_def, one_pow, one_zpow, Units.val_one, one_mul,
    jimboWeightedTrace_one_eq_pow_orbitCount, ← componentCount_eq_orbitCount]

/-- Over a field $K$ in which $(N : K) \neq 0$, the reduced $\mathfrak{sl}_N$ Jimbo trace at
$q = 1$ evaluates to $N^{c(\beta) - 1}$. -/
theorem jimboReducedTrace_one_param {K : Type*} [Field K] {N : ℕ} (β : MarkovBraid)
    (hN : (N : K) ≠ 0) :
    β.jimboReducedTrace (N := N) (1 : Kˣ) = (N : K) ^ (β.componentCount - 1) := by
  have hcpos : 1 ≤ β.componentCount := componentCount_pos β
  have hc : β.componentCount = (β.componentCount - 1) + 1 := by omega
  rw [jimboReducedTrace_def, jimboTrace_one_param, hc, pow_succ]
  simp only [jimboWeight_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  exact mul_div_cancel_right₀ _ hN

/-- Over a field $K$ in which $(N : K) \neq 0$, the reduced $\mathfrak{sl}_N$ Jimbo trace of any
knot braid evaluates to $1$ at $q = 1$. -/
theorem IsKnot.jimboReducedTrace_one_param {K : Type*} [Field K] {N : ℕ} {β : MarkovBraid}
    (hβ : β.IsKnot) (hN : (N : K) ≠ 0) :
    β.jimboReducedTrace (N := N) (1 : Kˣ) = 1 := by
  rw [PaperLib.MarkovBraid.jimboReducedTrace_one_param β hN, (isKnot_iff β).mp hβ, Nat.sub_self,
    pow_zero]

end MarkovBraid

end PaperLib
