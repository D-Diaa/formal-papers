module

public import PaperLib.NumberTheory.ModularityLifting.RibetLatticeExtension.BlockExtension
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.Tactic.Linarith

/-!
# Ribet's Non-Semisimple Lattice Theorem for Residual Extensions

This module establishes **Ribet's Non-Semisimple Lattice Theorem** (Ribet 1976, Proposition 2.1)
completely from standard Lean axioms on finite free representations over adically complete discrete
valuation rings and deduces the two-dimensional dual character lattice corollary:

1. **Irreducibility, uniformizer reduction, and full sublattice freeness**:
   `IsIrreducibleRep`, `isIrreducibleRep_charLinRep`, `modUniformizerRep`, `matGLToLinRep`,
   `mapGLHom`, `nonempty_basis_fin_of_pow_smul_top_le`, `span_e0_bot_lt_top`, `rotFourMat`,
   `rotFourRepInt`, and `isIrreducibleRep_ratRotFour`.
2. **Ribet's Non-Semisimple Lattice Theorem (Ribet 1976, Proposition 2.1)**:
   `ribet_nonsplit_lattice_extension`, `ribet_nonsplit_lattice_gl`, and the two-dimensional
   character dual lattice corollary `ribet_nonsplit_dual_char_lattices_fin_two`.

## References

- K. A. Ribet, *A modular construction of unramified $p$-extensions of $\mathbb{Q}(\mu_p)$*,
  Invent. Math. 34 (1976), 151–162 (Proposition 2.1).
- K. A. Ribet, *On modular representations of $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$
  arising from modular forms*, Invent. Math. 100 (1990), 431–476.
- J. Bellaïche and G. Chenevier, *Families of Galois representations and Selmer groups*,
  Astérisque 324 (2009), Ch. 1.
-/

@[expose] public section

open scoped Pointwise
open ModularityLifting.RibetLattice.BlockExtension

namespace ModularityLifting.RibetLattice.ResidualExtension

/-! ### 1. Irreducibility, Uniformizer Reduction, and Full Sublattice Freeness -/

section LatticeFoundations

/-- Irreducibility predicate for a $K$-linear representation
(`\label{def:re-lattice-reduction}`). -/
def IsIrreducibleRep {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) : Prop :=
  Nontrivial V ∧ ∀ W : Submodule K V, IsGStable ρ W → W = ⊥ ∨ W = ⊤

/-- Every $1$-dimensional character representation over a field $K$ is irreducible
(`\label{def:re-lattice-reduction}`). -/
theorem isIrreducibleRep_charLinRep {K G : Type*} [Field K] [Group G] (χ : G →* Kˣ) :
    IsIrreducibleRep (charLinRep χ) :=
  ⟨inferInstance, fun W _ ↦ Ideal.eq_bot_or_top W⟩

/-- Mod-$\varpi$ reduction $R[G]$-representation on $M / \varpi M$
(`\label{def:re-lattice-reduction}`). -/
def modUniformizerRep {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ϖ : R) (ρ : G →* (M →ₗ[R] M)) :
    G →* ((M ⧸ (ϖ • (⊤ : Submodule R M))) →ₗ[R] (M ⧸ (ϖ • (⊤ : Submodule R M)))) :=
  quotRepOfStable ρ (ϖ • ⊤) (isGStable_smul (isGStable_top ρ) ϖ)

/-- Evaluation formula for `modUniformizerRep`. -/
@[simp]
lemma modUniformizerRep_mk {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
    (ϖ : R) (ρ : G →* (M →ₗ[R] M)) (g : G) (m : M) :
    modUniformizerRep ϖ ρ g (Submodule.Quotient.mk m) = Submodule.Quotient.mk (ρ g m) := rfl

/-- Linear representation on $R^n$ induced by $G \to \mathrm{GL}_n(R)$
(`\label{def:re-lattice-reduction}`). -/
def matGLToLinRep {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) : G →* ((Fin n → R) →ₗ[R] (Fin n → R)) where
  toFun g :=
    { toFun := fun v ↦ (ρ g : Matrix (Fin n) (Fin n) R).mulVec v
      map_add' := fun v w ↦ Matrix.mulVec_add _ v w
      map_smul' := fun r v ↦ Matrix.mulVec_smul _ r v }
  map_one' := LinearMap.ext fun v ↦ by
    change ((ρ 1 : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R).mulVec v = v
    rw [map_one]
    exact Matrix.one_mulVec v
  map_mul' g h := LinearMap.ext fun v ↦ by
    change ((ρ (g * h) : Matrix.GeneralLinearGroup (Fin n) R) :
      Matrix (Fin n) (Fin n) R).mulVec v =
      (ρ g : Matrix (Fin n) (Fin n) R).mulVec ((ρ h : Matrix (Fin n) (Fin n) R).mulVec v)
    rw [map_mul, Units.val_mul, Matrix.mulVec_mulVec]

/-- Evaluation formula for `matGLToLinRep`. -/
@[simp]
lemma matGLToLinRep_apply {R G : Type*} [CommRing R] [Group G] {n : ℕ}
    (ρ : G →* Matrix.GeneralLinearGroup (Fin n) R) (g : G) (v : Fin n → R) :
    matGLToLinRep ρ g v = (ρ g : Matrix (Fin n) (Fin n) R).mulVec v := rfl

/-- Base-change homomorphism $\mathrm{GL}_n(R) \to \mathrm{GL}_n(S)$
(`\label{def:re-lattice-reduction}`). -/
def mapGLHom {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S) :
    Matrix.GeneralLinearGroup (Fin n) R →* Matrix.GeneralLinearGroup (Fin n) S :=
  Units.map f.mapMatrix.toMonoidHom

/-- Underlying matrix formula for `mapGLHom`. -/
@[simp]
lemma coe_mapGLHom_apply {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (f : R →+* S)
    (M : Matrix.GeneralLinearGroup (Fin n) R) :
    (mapGLHom f M : Matrix (Fin n) (Fin n) S) = f.mapMatrix (M : Matrix (Fin n) (Fin n) R) := rfl

/-- Any full sublattice $L' \le R^n$ over a PID domain containing $\varpi^m R^n$ ($\varpi \ne 0$)
admits a free $R$-basis indexed by `Fin n` (`\label{lem:re-full-sublattice-free}`). -/
theorem nonempty_basis_fin_of_pow_smul_top_le {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] {n : ℕ} {ϖ : R} (hϖ : ϖ ≠ 0) {L' : Submodule R (Fin n → R)}
    {m : ℕ} (hfull : (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ L') :
    Nonempty (Module.Basis (Fin n) R L') := by
  let ⟨r, snf⟩ := L'.smithNormalForm (Pi.basisFun R (Fin n))
  have hsurj : Function.Surjective snf.f := fun i ↦ by
    by_contra hi
    have hmem : (ϖ ^ m) • snf.bM i ∈ L' :=
      hfull (Submodule.smul_mem_pointwise_smul (snf.bM i) (ϖ ^ m) ⊤ trivial)
    have hz : snf.bM.coord i ((ϖ ^ m) • snf.bM i) = 0 :=
      LinearMap.mem_ker.mp (snf.le_ker_coord_of_notMem_range hi hmem)
    rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same,
      smul_eq_mul, mul_one] at hz
    exact pow_ne_zero m hϖ hz
  exact ⟨snf.bN.reindex (Equiv.ofBijective snf.f ⟨snf.f.injective, hsurj⟩)⟩

/-- Over a commutative ring $R$ with irreducible element $\varpi$, the residual line spanned by the
first standard basis vector in $R^2 / \varpi R^2$ is strictly between $\bot$ and $\top$
(`\label{lem:re-full-sublattice-free}`). -/
theorem span_e0_bot_lt_top {R : Type*} [CommRing R] {ϖ : R}
    (hϖ : Irreducible ϖ) :
    let Q₀ := (Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))
    let e₀ : Q₀ := Submodule.Quotient.mk ![1, 0]
    ⊥ < Submodule.span R {e₀} ∧ Submodule.span R {e₀} < ⊤ := by
  intro Q₀ e₀
  constructor
  · refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have he0 : e₀ = 0 := (Submodule.mem_bot R).mp (hbot ▸ Submodule.subset_span (rfl : e₀ ∈ {e₀}))
    rw [Submodule.Quotient.mk_eq_zero] at he0
    rcases (Submodule.mem_smul_pointwise_iff_exists _ ϖ ⊤).mp he0 with ⟨u, _, hu⟩
    have h0_c : ϖ * u 0 = 1 := congrFun hu 0
    exact hϖ.not_isUnit ⟨⟨ϖ, u 0, h0_c, mul_comm ϖ (u 0) ▸ h0_c⟩, rfl⟩
  · rw [lt_top_iff_ne_top]
    intro htop
    have hmem : (Submodule.Quotient.mk ![0, 1] : Q₀) ∈ Submodule.span R {e₀} := htop.symm ▸ trivial
    rcases Submodule.mem_span_singleton.mp hmem with ⟨r, hr⟩
    change Submodule.Quotient.mk (r • ![1, 0]) = Submodule.Quotient.mk ![0, 1] at hr
    rw [Submodule.Quotient.eq] at hr
    rcases (Submodule.mem_smul_pointwise_iff_exists _ ϖ ⊤).mp hr with ⟨u, _, hu⟩
    have h1_c := congrFun hu 1
    simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, mul_zero, zero_sub] at h1_c
    have h1 : ϖ * (-u 1) = 1 := by linear_combination -h1_c
    exact hϖ.not_isUnit ⟨⟨ϖ, -u 1, h1, mul_comm ϖ (-u 1) ▸ h1⟩, rfl⟩

/-- Explicit $2 \times 2$ integer rotation matrix for `a : ZMod 4`
(`\label{ex:re-rat-rot-four}`). -/
def rotFourMat (a : ZMod 4) : Matrix (Fin 2) (Fin 2) ℤ :=
  match a.val with
  | 0 => Matrix.of ![![1, 0], ![0, 1]]
  | 1 => Matrix.of ![![0, -1], ![1, 0]]
  | 2 => Matrix.of ![![-1, 0], ![0, -1]]
  | _ => Matrix.of ![![0, 1], ![-1, 0]]

/-- Identity property of `rotFourMat`. -/
@[simp]
lemma rotFourMat_zero : rotFourMat 0 = 1 := by
  ext i j
  fin_cases i
  · fin_cases j
    · rfl
    · rfl
  · fin_cases j
    · rfl
    · rfl

/-- Addition-to-multiplication law for `rotFourMat`. -/
lemma rotFourMat_add (a b : ZMod 4) : rotFourMat (a + b) = rotFourMat a * rotFourMat b := by
  revert a b
  decide

/-- Rotation representation of `Multiplicative (ZMod 4)` on $\mathbb{Z}^2$
(`\label{ex:re-rat-rot-four}`). -/
def rotFourRepInt : Multiplicative (ZMod 4) →* Matrix.GeneralLinearGroup (Fin 2) ℤ where
  toFun g :=
    { val := rotFourMat (Multiplicative.toAdd g)
      inv := rotFourMat (-Multiplicative.toAdd g)
      val_inv := by rw [← rotFourMat_add, add_neg_cancel, rotFourMat_zero]
      inv_val := by rw [← rotFourMat_add, neg_add_cancel, rotFourMat_zero] }
  map_one' := Units.ext rotFourMat_zero
  map_mul' g h := Units.ext (by
    change rotFourMat (Multiplicative.toAdd (g * h)) =
      rotFourMat (Multiplicative.toAdd g) * rotFourMat (Multiplicative.toAdd h)
    rw [toAdd_mul, rotFourMat_add])

/-- Underlying matrix of `rotFourRepInt`. -/
@[simp]
lemma coe_rotFourRepInt (g : Multiplicative (ZMod 4)) :
    (rotFourRepInt g : Matrix (Fin 2) (Fin 2) ℤ) = rotFourMat (Multiplicative.toAdd g) := rfl

/-- Two-dimensional irreducibility witness: `rotFourRepInt` is irreducible over $\mathbb{Q}$
(`\label{ex:re-rat-rot-four}`). -/
theorem isIrreducibleRep_ratRotFour :
    IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap ℤ ℚ)).comp rotFourRepInt)) := by
  refine ⟨inferInstance, fun W hW ↦ ?_⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · refine Or.inr (eq_top_iff.mpr ?_)
    obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hJv : (Matrix.of ![![(0 : ℚ), -1], ![1, 0]]).mulVec v ∈ W := by
      convert isGStable_iff.mp hW (Multiplicative.ofAdd (1 : ZMod 4)) v hvW using 1
      have hrot1 : rotFourMat 1 = Matrix.of ![![0, -1], ![1, 0]] := rfl
      change (Matrix.of ![![(0 : ℚ), -1], ![1, 0]]).mulVec v =
        ((algebraMap ℤ ℚ).mapMatrix (rotFourMat 1)).mulVec v
      rw [hrot1]
      ext i
      fin_cases i
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hd_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := by
      by_cases hx : v 0 = 0
      · have hy : v 1 ≠ 0 := fun hy ↦ hv0 (by
          ext i
          fin_cases i
          · exact hx
          · exact hy)
        linarith [sq_pos_of_ne_zero hy, sq_nonneg (v 0)]
      · linarith [sq_pos_of_ne_zero hx, sq_nonneg (v 1)]
    have hd_ne : v 0 ^ 2 + v 1 ^ 2 ≠ 0 := ne_of_gt hd_pos
    have he0_d : (v 0 ^ 2 + v 1 ^ 2) • ![(1 : ℚ), 0] ∈ W := by
      convert W.sub_mem (W.smul_mem (v 0) hvW) (W.smul_mem (v 1) hJv) using 1
      ext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
          mul_one, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      · simp only [Fin.isValue, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul,
          mul_zero, Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
    have he1_d : (v 0 ^ 2 + v 1 ^ 2) • ![(0 : ℚ), 1] ∈ W := by
      convert W.add_mem (W.smul_mem (v 1) hvW) (W.smul_mem (v 0) hJv) using 1
      ext i
      fin_cases i
      · simp only [Fin.isValue, Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
          mul_zero, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_one]
        ring
      · simp only [Fin.isValue, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul,
          mul_one, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.empty_val', Matrix.cons_val_fin_one]
        ring
    have he0 : ![(1 : ℚ), 0] ∈ W := by
      have hm := W.smul_mem (v 0 ^ 2 + v 1 ^ 2)⁻¹ he0_d
      rwa [smul_smul, inv_mul_cancel₀ hd_ne, one_smul] at hm
    have he1 : ![(0 : ℚ), 1] ∈ W := by
      have hm := W.smul_mem (v 0 ^ 2 + v 1 ^ 2)⁻¹ he1_d
      rwa [smul_smul, inv_mul_cancel₀ hd_ne, one_smul] at hm
    intro u _
    have hu_eq : u = u 0 • ![(1 : ℚ), 0] + u 1 • ![(0 : ℚ), 1] := by
      ext i
      fin_cases i
      · simp
      · simp
    rw [hu_eq]
    exact W.add_mem (W.smul_mem (u 0) he0) (W.smul_mem (u 1) he1)

end LatticeFoundations

/-! ### 2. Ribet's Non-Semisimple Lattice Theorem (Ribet 1976, Proposition 2.1) -/

section RibetLattice

private lemma exists_rLinear_section_of_irreducible {R Q : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {ϖ : R} (hϖ : Irreducible ϖ) [AddCommGroup Q] [Module R Q]
    (hQ : ∀ q : Q, ϖ • q = 0) (S : Submodule R Q) :
    ∃ σ : (Q ⧸ S) →ₗ[R] Q, S.mkQ.comp σ = LinearMap.id := by
  let I := Ideal.span {ϖ}
  have hmax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let instF : Field (R ⧸ I) := Ideal.Quotient.field I
  let hQ_tor : Module.IsTorsionBy R Q ϖ := hQ
  let hQS_tor : Module.IsTorsionBy R (Q ⧸ S) ϖ := hQ_tor.quotient S
  let instMQ : Module (R ⧸ I) Q := hQ_tor.module
  let instMQS : Module (R ⧸ I) (Q ⧸ S) := hQS_tor.module
  let πk : Q →ₗ[R ⧸ I] (Q ⧸ S) :=
    { toFun := S.mkQ
      map_add' := S.mkQ.map_add
      map_smul' := fun c q ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
        exact S.mkQ.map_smul r q }
  obtain ⟨σk, hσk⟩ :=
    LinearMap.exists_rightInverse_of_surjective πk (LinearMap.range_eq_top.mpr S.mkQ_surjective)
  refine ⟨{ toFun := σk, map_add' := σk.map_add, map_smul' := fun r u ↦ ?_ },
    LinearMap.ext fun u ↦ LinearMap.congr_fun hσk u⟩
  exact σk.map_smul (Ideal.Quotient.mk I r) u

private lemma smul_top_eq_comap_smul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (L : Submodule R M) (r : R) : r • (⊤ : Submodule R L) = (r • L).comap L.subtype := by
  ext ⟨x, hx⟩
  simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_smul_pointwise_iff_exists]
  exact ⟨fun ⟨⟨y, hy⟩, _, hxy⟩ ↦ ⟨y, hy, congrArg Subtype.val hxy⟩,
    fun ⟨y, hy, hxy⟩ ↦ ⟨⟨y, hy⟩, trivial, Subtype.ext hxy⟩⟩

private structure RibetChainNode {R G : Type*} [CommRing R] [Group G] {n : ℕ} (ϖ : R)
    (ρ : G →* ((Fin n → R) →ₗ[R] (Fin n → R)))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (ρW₁ : G →* (W₁ →ₗ[R] W₁)) (ρW₂ : G →* (W₂ →ₗ[R] W₂)) where
  A : Submodule R (Fin n → R)
  B : Submodule R (Fin n → R)
  hA : IsGStable ρ A
  hB : IsGStable ρ B
  hBA : B ≤ A
  hϖA : ϖ • A ≤ B
  m : ℕ
  hpow : (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ A
  hsum : B ⊔ (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) = A
  f₂ : A →ₗ[R] W₂
  hf₂_surj : Function.Surjective f₂
  hf₂_ker : LinearMap.ker f₂ = B.comap A.subtype
  hf₂_eq : ∀ g : G, ∀ a : A, f₂ (subrepOfStable ρ A hA g a) = ρW₂ g (f₂ a)
  f₁ : B →ₗ[R] W₁
  hf₁_surj : Function.Surjective f₁
  hf₁_ker : LinearMap.ker f₁ = (ϖ • A).comap B.subtype
  hf₁_eq : ∀ g : G, ∀ b : B, f₁ (subrepOfStable ρ B hB g b) = ρW₁ g (f₁ b)

private noncomputable def ribetChainZero {R G : Type*} [CommRing R] [Group G] {n : ℕ} (ϖ : R)
    (ρ : G →* ((Fin n → R) →ₗ[R] (Fin n → R)))
    (W₁ : Submodule R ((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))))
    (hW₁_st : IsGStable (modUniformizerRep ϖ ρ) W₁) :
    RibetChainNode ϖ ρ (subrepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st)
      (quotRepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st) :=
  let mk₀ := Submodule.mkQ (ϖ • (⊤ : Submodule R (Fin n → R)))
  let B₀ := W₁.comap mk₀
  have hB₀ : IsGStable ρ B₀ := isGStable_iff.mpr fun g x hx ↦ isGStable_iff.mp hW₁_st g _ hx
  have hϖB₀ : ϖ • (⊤ : Submodule R (Fin n → R)) ≤ B₀ := fun x hx ↦ by
    change mk₀ x ∈ W₁
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr hx]
    exact W₁.zero_mem
  { A := ⊤
    B := B₀
    hA := isGStable_top ρ
    hB := hB₀
    hBA := le_top
    hϖA := hϖB₀
    m := 0
    hpow := by simp
    hsum := by simp
    f₂ := (W₁.mkQ.comp mk₀).comp (Submodule.topEquiv.toLinearMap)
    hf₂_surj := (W₁.mkQ_surjective.comp (Submodule.mkQ_surjective _)).comp
      Submodule.topEquiv.surjective
    hf₂_ker := by
      ext ⟨x, _⟩
      simp [B₀, Submodule.Quotient.mk_eq_zero]
    hf₂_eq := fun _ _ ↦ rfl
    f₁ := mk₀.restrict (fun _ hx ↦ hx)
    hf₁_surj := fun w₁ ↦ by
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective _ w₁.1
      have hxB : x ∈ B₀ := by
        change mk₀ x ∈ W₁
        rw [hx]
        exact w₁.2
      exact ⟨⟨x, hxB⟩, Subtype.ext hx⟩
    hf₁_ker := by
      ext ⟨x, _⟩
      rw [LinearMap.mem_ker, Subtype.ext_iff, LinearMap.restrict_apply, Submodule.mem_comap,
        Submodule.coe_subtype]
      exact Submodule.Quotient.mk_eq_zero (ϖ • (⊤ : Submodule R (Fin n → R)))
    hf₁_eq := fun _ _ ↦ rfl }

private lemma ribetChainSubquotEquivs {R G : Type*} [CommRing R] [IsDomain R]
    [Group G] {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ : G →* ((Fin n → R) →ₗ[R] (Fin n → R)))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (ρW₁ : G →* (W₁ →ₗ[R] W₁)) (ρW₂ : G →* (W₂ →ₗ[R] W₂))
    (st : RibetChainNode ϖ ρ ρW₁ ρW₂) :
    let L' := st.B
    let Q' := L' ⧸ (ϖ • (⊤ : Submodule R L'))
    let mk' : L' →ₗ[R] Q' := Submodule.mkQ _
    let ρL' := modUniformizerRep ϖ (subrepOfStable ρ L' st.hB)
    ∃ (K_sub : Submodule R Q') (hK_stable : IsGStable ρL' K_sub)
      (eK : K_sub ≃ₗ[R] W₂) (eQ : (Q' ⧸ K_sub) ≃ₗ[R] W₁),
      IsEquivariantEquiv (subrepOfStable ρL' K_sub hK_stable) ρW₂ eK ∧
        IsEquivariantEquiv (quotRepOfStable ρL' K_sub hK_stable) ρW₁ eQ ∧
        LinearMap.ker (K_sub.mkQ.comp mk') = (ϖ • st.A).comap L'.subtype := by
  intro L' Q' mk' ρL'
  have hϖ_inj : ∀ {x y : Fin n → R}, ϖ • x = ϖ • y → x = y := fun h ↦
    funext fun i ↦ mul_left_cancel₀ hϖ.ne_zero (congrFun h i)
  let α₂_raw : st.A →ₗ[R] Q' :=
    { toFun := fun a ↦ mk' ⟨ϖ • a.1, st.hϖA (Submodule.smul_mem_pointwise_smul a.1 ϖ st.A a.2)⟩
      map_add' := fun a₁ a₂ ↦ by
        rw [← map_add]
        exact congrArg mk' (Subtype.ext (smul_add ϖ a₁.1 a₂.1))
      map_smul' := fun r a ↦ by
        rw [RingHom.id_apply, ← map_smul]
        exact congrArg mk' (Subtype.ext (smul_comm ϖ r a.1)) }
  let K_sub : Submodule R Q' := LinearMap.range α₂_raw
  have hK_stable : IsGStable ρL' K_sub := by
    rw [isGStable_iff]
    rintro g _ ⟨a, rfl⟩
    refine ⟨subrepOfStable ρ st.A st.hA g a, ?_⟩
    change mk' ⟨ϖ • ρ g a.1, _⟩ = Submodule.Quotient.mk ⟨ρ g (ϖ • a.1), _⟩
    rw [Submodule.mkQ_apply]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (ρ g) ϖ a.1).symm)
  let α₂ : st.A →ₗ[R] K_sub := α₂_raw.rangeRestrict
  have hα₂_surj : Function.Surjective α₂ := LinearMap.surjective_rangeRestrict α₂_raw
  have hα₂_ker : LinearMap.ker α₂ = LinearMap.ker st.f₂ := by
    rw [st.hf₂_ker]
    ext a
    rw [LinearMap.mem_ker, Subtype.ext_iff, Submodule.mem_comap, Submodule.coe_subtype]
    change Submodule.Quotient.mk (⟨ϖ • a.1, _⟩ : L') = (0 : Q') ↔ a.1 ∈ st.B
    rw [Submodule.Quotient.mk_eq_zero, smul_top_eq_comap_smul L' ϖ, Submodule.mem_comap,
      Submodule.coe_subtype, Submodule.mem_smul_pointwise_iff_exists]
    exact ⟨fun ⟨y, hy, hxy⟩ ↦ (hϖ_inj hxy.symm) ▸ hy, fun ha ↦ ⟨a.1, ha, rfl⟩⟩
  let eα₂ := LinearMap.quotKerEquivOfSurjective α₂ hα₂_surj
  let eq₂ := Submodule.quotEquivOfEq _ _ hα₂_ker
  let ef₂ := LinearMap.quotKerEquivOfSurjective st.f₂ st.hf₂_surj
  let eK₀ : K_sub ≃ₗ[R] W₂ := eα₂.symm.trans (eq₂.trans ef₂)
  have heK_α₂ : ∀ a : st.A, eK₀ (α₂ a) = st.f₂ a := fun a ↦ by
    have h1 : eα₂.symm (α₂ a) = Submodule.Quotient.mk a :=
      eα₂.symm_apply_apply (Submodule.Quotient.mk a)
    change ef₂ (eq₂ (eα₂.symm (α₂ a))) = st.f₂ a
    rw [h1]
    rfl
  have heK_eq : IsEquivariantEquiv (subrepOfStable ρL' K_sub hK_stable) ρW₂ eK₀ := fun g x ↦ by
    obtain ⟨a, rfl⟩ := hα₂_surj x
    have hga : subrepOfStable ρL' K_sub hK_stable g (α₂ a) =
        α₂ (subrepOfStable ρ st.A st.hA g a) := by
      apply Subtype.ext
      change Submodule.Quotient.mk ⟨ρ g (ϖ • a.1), _⟩ = mk' ⟨ϖ • ρ g a.1, _⟩
      rw [Submodule.mkQ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext (map_smul (ρ g) ϖ a.1))
    exact (congrArg eK₀ hga).trans
      ((heK_α₂ _).trans ((st.hf₂_eq g a).trans (congrArg (ρW₂ g) (heK_α₂ a).symm)))
  let α₁ : L' →ₗ[R] (Q' ⧸ K_sub) := K_sub.mkQ.comp mk'
  have hα₁_surj : Function.Surjective α₁ := K_sub.mkQ_surjective.comp (Submodule.mkQ_surjective _)
  have hα₁_ker_raw : LinearMap.ker α₁ = (ϖ • st.A).comap L'.subtype := by
    ext b
    simp only [LinearMap.mem_ker, α₁, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · rintro ⟨a, ha⟩
      change Submodule.Quotient.mk _ = Submodule.Quotient.mk b at ha
      rw [Submodule.Quotient.eq, smul_top_eq_comap_smul L' ϖ] at ha
      have hmemA : ϖ • a.1 ∈ ϖ • st.A := Submodule.smul_mem_pointwise_smul a.1 ϖ st.A a.2
      have hmemL : ϖ • a.1 - b.1 ∈ ϖ • st.A := (Submodule.map_mono st.hBA) ha
      have hb : b.1 = ϖ • a.1 - (ϖ • a.1 - b.1) := by abel
      rw [hb]
      exact (ϖ • st.A).sub_mem hmemA hmemL
    · intro hb
      rcases (Submodule.mem_smul_pointwise_iff_exists b.1 ϖ st.A).mp hb with ⟨a, ha, hab⟩
      refine ⟨⟨a, ha⟩, ?_⟩
      change mk' ⟨ϖ • a, _⟩ = Submodule.Quotient.mk b
      rw [Submodule.mkQ_apply]
      exact congrArg Submodule.Quotient.mk (Subtype.ext hab)
  have hα₁_ker : LinearMap.ker α₁ = LinearMap.ker st.f₁ := hα₁_ker_raw.trans st.hf₁_ker.symm
  let eα₁ := LinearMap.quotKerEquivOfSurjective α₁ hα₁_surj
  let eq₁ := Submodule.quotEquivOfEq _ _ hα₁_ker
  let ef₁ := LinearMap.quotKerEquivOfSurjective st.f₁ st.hf₁_surj
  let eQ₀ : (Q' ⧸ K_sub) ≃ₗ[R] W₁ := eα₁.symm.trans (eq₁.trans ef₁)
  have heQ_α₁ : ∀ b : L', eQ₀ (α₁ b) = st.f₁ b := fun b ↦ by
    have h1 : eα₁.symm (α₁ b) = Submodule.Quotient.mk b :=
      eα₁.symm_apply_apply (Submodule.Quotient.mk b)
    change ef₁ (eq₁ (eα₁.symm (α₁ b))) = st.f₁ b
    rw [h1]
    rfl
  have heQ_eq : IsEquivariantEquiv (quotRepOfStable ρL' K_sub hK_stable) ρW₁ eQ₀ := fun g u ↦ by
    obtain ⟨b, rfl⟩ := hα₁_surj u
    have hgb : quotRepOfStable ρL' K_sub hK_stable g (α₁ b) =
        α₁ (subrepOfStable ρ L' st.hB g b) := rfl
    exact (congrArg eQ₀ hgb).trans
      ((heQ_α₁ _).trans ((st.hf₁_eq g b).trans (congrArg (ρW₁ g) (heQ_α₁ b).symm)))
  exact ⟨K_sub, hK_stable, eK₀, eQ₀, heK_eq, heQ_eq, hα₁_ker_raw⟩

private lemma ribetChainNextNode {R G : Type*} [CommRing R] [Group G] {n : ℕ} {ϖ : R}
    (ρ : G →* ((Fin n → R) →ₗ[R] (Fin n → R)))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (ρW₁ : G →* (W₁ →ₗ[R] W₁)) (ρW₂ : G →* (W₂ →ₗ[R] W₂))
    (st : RibetChainNode ϖ ρ ρW₁ ρW₂)
    (hpow_L' : (ϖ ^ (st.m + 1)) • (⊤ : Submodule R (Fin n → R)) ≤ st.B)
    (K_sub : Submodule R (st.B ⧸ (ϖ • (⊤ : Submodule R st.B))))
    (hK_stable : IsGStable (modUniformizerRep ϖ (subrepOfStable ρ st.B st.hB)) K_sub)
    (eK : K_sub ≃ₗ[R] W₂)
    (eQ : ((st.B ⧸ (ϖ • (⊤ : Submodule R st.B))) ⧸ K_sub) ≃ₗ[R] W₁)
    (heK_eq : IsEquivariantEquiv
      (subrepOfStable (modUniformizerRep ϖ (subrepOfStable ρ st.B st.hB)) K_sub hK_stable)
      ρW₂ eK)
    (heQ_eq : IsEquivariantEquiv
      (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ st.B st.hB)) K_sub hK_stable)
      ρW₁ eQ)
    (hα₁_ker : LinearMap.ker (K_sub.mkQ.comp (Submodule.mkQ (ϖ • (⊤ : Submodule R st.B)))) =
      (ϖ • st.A).comap st.B.subtype)
    (s : ((st.B ⧸ (ϖ • (⊤ : Submodule R st.B))) ⧸ K_sub) →ₗ[R]
      (st.B ⧸ (ϖ • (⊤ : Submodule R st.B))))
    (hs_id : K_sub.mkQ.comp s = LinearMap.id)
    (hs_eq : ∀ g : G, (modUniformizerRep ϖ (subrepOfStable ρ st.B st.hB) g).comp s =
      s.comp (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ st.B st.hB))
        K_sub hK_stable g)) :
    ∃ st' : RibetChainNode ϖ ρ ρW₁ ρW₂, st'.A = st.B ∧ st'.m = st.m + 1 := by
  let L' := st.B
  let Q' := L' ⧸ (ϖ • (⊤ : Submodule R L'))
  let mk' : L' →ₗ[R] Q' := Submodule.mkQ _
  let ρL' := modUniformizerRep ϖ (subrepOfStable ρ L' st.hB)
  let α₁ : L' →ₗ[R] (Q' ⧸ K_sub) := K_sub.mkQ.comp mk'
  have hs_mk : ∀ u : Q' ⧸ K_sub, K_sub.mkQ (s u) = u := LinearMap.congr_fun hs_id
  let B'_sub : Submodule R L' := (LinearMap.range s).comap mk'
  let B' : Submodule R (Fin n → R) := B'_sub.map L'.subtype
  have hmem_B' : ∀ x : Fin n → R, x ∈ B' ↔ ∃ hx : x ∈ L', ∃ u, s u = mk' ⟨x, hx⟩ := by
    intro x
    simp only [B', B'_sub, Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
      LinearMap.mem_range]
    exact ⟨fun ⟨⟨y, hy⟩, hmy, hyx⟩ ↦ hyx ▸ ⟨hy, hmy⟩, fun ⟨hx, hmx⟩ ↦ ⟨⟨x, hx⟩, hmx, rfl⟩⟩
  have hB'_le : B' ≤ L' := Submodule.map_subtype_le L' B'_sub
  have hB'_stable : IsGStable ρ B' := by
    rw [isGStable_iff]
    intro g x hx
    rcases (hmem_B' x).mp hx with ⟨hxL, u, hu⟩
    refine (hmem_B' (ρ g x)).mpr
      ⟨isGStable_iff.mp st.hB g x hxL, quotRepOfStable ρL' K_sub hK_stable g u, ?_⟩
    have hsg := LinearMap.congr_fun (hs_eq g) u
    dsimp only [LinearMap.comp_apply] at hsg
    rw [← hsg, hu]
    rfl
  have hϖL'_le : ϖ • L' ≤ B' := fun x hx ↦ by
    have hL : x ∈ L' := by
      rcases (Submodule.mem_smul_pointwise_iff_exists x ϖ L').mp hx with ⟨y, hy, rfl⟩
      exact L'.smul_mem ϖ hy
    refine (hmem_B' x).mpr ⟨hL, 0, ?_⟩
    rw [map_zero]
    symm
    change Submodule.Quotient.mk (⟨x, hL⟩ : L') = (0 : Q')
    rw [Submodule.Quotient.mk_eq_zero, smul_top_eq_comap_smul L' ϖ]
    exact hx
  have hproj_mem : ∀ q : Q', q - s (K_sub.mkQ q) ∈ K_sub := fun q ↦ by
    rw [← Submodule.Quotient.mk_eq_zero]
    change K_sub.mkQ (q - s (K_sub.mkQ q)) = 0
    rw [map_sub, hs_mk, sub_self]
  have hB'_sup_ϖA : B' ⊔ ϖ • st.A = L' := by
    refine le_antisymm (sup_le hB'_le st.hϖA) (fun x hx ↦ ?_)
    let q : Q' := mk' ⟨x, hx⟩
    obtain ⟨b₁, hb₁⟩ := Submodule.mkQ_surjective _ (s (K_sub.mkQ q))
    have hb₁_B' : b₁.1 ∈ B' := (hmem_B' b₁.1).mpr ⟨b₁.2, K_sub.mkQ q, hb₁.symm⟩
    have hdiff_ker : ⟨x, hx⟩ - b₁ ∈ LinearMap.ker α₁ := by
      rw [LinearMap.mem_ker]
      change K_sub.mkQ (mk' (⟨x, hx⟩ - b₁)) = 0
      have hmk_diff : mk' (⟨x, hx⟩ - b₁) = q - s (K_sub.mkQ q) := by
        rw [map_sub]
        exact congrArg (q - ·) hb₁
      rw [hmk_diff]
      exact (Submodule.Quotient.mk_eq_zero K_sub).mpr (hproj_mem q)
    rw [hα₁_ker] at hdiff_ker
    have hx_eq : x = b₁.1 + (x - b₁.1) := by abel
    rw [hx_eq]
    exact Submodule.add_mem_sup hb₁_B' hdiff_ker
  have hsum_next : B' ⊔ (ϖ ^ (st.m + 1)) • (⊤ : Submodule R (Fin n → R)) = L' := by
    have hϖA_eq : ϖ • st.A = ϖ • L' ⊔ (ϖ ^ (st.m + 1)) • (⊤ : Submodule R (Fin n → R)) := by
      rw [← st.hsum, Submodule.smul_sup', pow_succ', mul_smul]
    calc
      B' ⊔ (ϖ ^ (st.m + 1)) • (⊤ : Submodule R (Fin n → R))
        = B' ⊔ (ϖ • L' ⊔ (ϖ ^ (st.m + 1)) • (⊤ : Submodule R (Fin n → R))) := by
          rw [← sup_assoc, sup_eq_left.mpr hϖL'_le]
      _ = L' := by rw [← hϖA_eq, hB'_sup_ϖA]
  let πK : Q' →ₗ[R] K_sub :=
    { toFun := fun q ↦ ⟨q - s (K_sub.mkQ q), hproj_mem q⟩
      map_add' := fun q₁ q₂ ↦ Subtype.ext (by
        simp only [Submodule.coe_add, map_add]
        abel)
      map_smul' := fun r q ↦ Subtype.ext (by simp [smul_sub]) }
  let f₂' : L' →ₗ[R] W₂ := eK.toLinearMap.comp (πK.comp mk')
  have hf₂'_surj : Function.Surjective f₂' := fun w₂ ↦ by
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ (eK.symm w₂).1
    refine ⟨b, ?_⟩
    have hbh : mk' b = (eK.symm w₂).1 := hb
    have hmk0 : K_sub.mkQ (mk' b) = 0 := by
      rw [hbh]
      exact (Submodule.Quotient.mk_eq_zero K_sub).mpr (eK.symm w₂).2
    have hπ : πK (mk' b) = eK.symm w₂ := by
      apply Subtype.ext
      change mk' b - s (K_sub.mkQ (mk' b)) = (eK.symm w₂).1
      rw [hmk0, map_zero, sub_zero, hbh]
    exact (congrArg eK hπ).trans (eK.apply_symm_apply w₂)
  have hf₂'_ker : LinearMap.ker f₂' = B'.comap L'.subtype := by
    ext b
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, hmem_B']
    change eK (πK (mk' b)) = 0 ↔ ∃ hx : b.1 ∈ L', ∃ u, s u = mk' ⟨b.1, hx⟩
    rw [LinearEquiv.map_eq_zero_iff, Subtype.ext_iff]
    change mk' b - s (K_sub.mkQ (mk' b)) = 0 ↔ ∃ hx : b.1 ∈ L', ∃ u, s u = mk' ⟨b.1, hx⟩
    rw [sub_eq_zero]
    constructor
    · intro hb
      exact ⟨b.2, K_sub.mkQ (mk' b), hb.symm⟩
    · rintro ⟨_, u, hu⟩
      have hsu : s (K_sub.mkQ (s u)) = s u := congrArg s (hs_mk u)
      exact hu.symm.trans (hsu.symm.trans (congrArg (fun q ↦ s (K_sub.mkQ q)) hu))
  have hf₂'_eq : ∀ g : G, ∀ b : L', f₂' (subrepOfStable ρ L' st.hB g b) = ρW₂ g (f₂' b) :=
    fun g b ↦ by
      have hπ_eq : πK (ρL' g (mk' b)) = subrepOfStable ρL' K_sub hK_stable g (πK (mk' b)) := by
        apply Subtype.ext
        have hsg := LinearMap.congr_fun (hs_eq g) (K_sub.mkQ (mk' b))
        dsimp only [LinearMap.comp_apply] at hsg
        have hquot : K_sub.mkQ (ρL' g (mk' b)) =
            quotRepOfStable ρL' K_sub hK_stable g (K_sub.mkQ (mk' b)) := rfl
        change ρL' g (mk' b) - s (K_sub.mkQ (ρL' g (mk' b))) =
          ρL' g (mk' b - s (K_sub.mkQ (mk' b)))
        rw [hquot, ← hsg, map_sub]
      exact (congrArg eK hπ_eq).trans (heK_eq g (πK (mk' b)))
  let incB' : B' →ₗ[R] L' := Submodule.inclusion hB'_le
  let f₁' : B' →ₗ[R] W₁ := eQ.toLinearMap.comp (α₁.comp incB')
  have hf₁'_surj : Function.Surjective f₁' := fun w₁ ↦ by
    obtain ⟨b, hb⟩ := Submodule.mkQ_surjective _ (s (eQ.symm w₁))
    have hb' : b.1 ∈ B' := (hmem_B' b.1).mpr ⟨b.2, eQ.symm w₁, hb.symm⟩
    refine ⟨⟨b.1, hb'⟩, ?_⟩
    have hbh : mk' ⟨b.1, b.2⟩ = s (eQ.symm w₁) := hb
    change eQ (K_sub.mkQ (mk' ⟨b.1, b.2⟩)) = w₁
    rw [hbh, hs_mk, eQ.apply_symm_apply]
  have hf₁'_ker : LinearMap.ker f₁' = (ϖ • L').comap B'.subtype := by
    ext ⟨x, hx⟩
    rcases (hmem_B' x).mp hx with ⟨hxL, u, hu⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    change eQ (K_sub.mkQ (mk' ⟨x, hxL⟩)) = 0 ↔ x ∈ ϖ • L'
    rw [LinearEquiv.map_eq_zero_iff]
    constructor
    · intro h0
      have hu0 : u = 0 := (hs_mk u).symm.trans ((congrArg K_sub.mkQ hu).trans h0)
      have hmk0 : mk' ⟨x, hxL⟩ = 0 := hu.symm.trans ((congrArg s hu0).trans s.map_zero)
      have hmem := (Submodule.Quotient.mk_eq_zero _).mp hmk0
      rwa [smul_top_eq_comap_smul L' ϖ] at hmem
    · intro hxϖ
      have hmem : (⟨x, hxL⟩ : L') ∈ ϖ • (⊤ : Submodule R L') := by
        rw [smul_top_eq_comap_smul L' ϖ]
        exact hxϖ
      have hmk0 : mk' ⟨x, hxL⟩ = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hmem
      rw [hmk0, map_zero]
  exact ⟨{
    A := L', B := B', hA := st.hB, hB := hB'_stable, hBA := hB'_le, hϖA := hϖL'_le,
    m := st.m + 1, hpow := hpow_L', hsum := hsum_next, f₂ := f₂', hf₂_surj := hf₂'_surj,
    hf₂_ker := hf₂'_ker, hf₂_eq := hf₂'_eq, f₁ := f₁', hf₁_surj := hf₁'_surj,
    hf₁_ker := hf₁'_ker, hf₁_eq := fun g b ↦ heQ_eq g (α₁ (incB' b)) }, rfl, rfl⟩

private lemma ribetChainStep {R G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Group G] {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ : G →* ((Fin n → R) →ₗ[R] (Fin n → R)))
    {W₁ W₂ : Type*} [AddCommGroup W₁] [Module R W₁] [AddCommGroup W₂] [Module R W₂]
    (ρW₁ : G →* (W₁ →ₗ[R] W₁)) (ρW₂ : G →* (W₂ →ₗ[R] W₂))
    (st : RibetChainNode ϖ ρ ρW₁ ρW₂)
    (h_all_split : ∀ (L' : Submodule R (Fin n → R)) (m : ℕ) (hL' : IsGStable ρ L')
      (K_sub : Submodule R (L' ⧸ (ϖ • (⊤ : Submodule R L'))))
      (hK : IsGStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) K_sub),
      (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ L' →
      Nonempty (Module.Basis (Fin n) R L') →
      (∃ (eK : K_sub ≃ₗ[R] W₂) (eQ : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) ≃ₗ[R] W₁),
        IsEquivariantEquiv (subrepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
            K_sub hK) ρW₂ eK ∧
          IsEquivariantEquiv (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
            K_sub hK) ρW₁ eQ) →
      (∃ s : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) →ₗ[R] (L' ⧸ (ϖ • (⊤ : Submodule R L'))),
        K_sub.mkQ.comp s = LinearMap.id ∧
          ∀ g : G, (modUniformizerRep ϖ (subrepOfStable ρ L' hL') g).comp s =
            s.comp (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) K_sub hK g)) ∨
        ∀ c : ExtCocycle R G ρW₂ ρW₁, extOneClass c = 0 ∨
          ¬ ∃ Φ : (L' ⧸ (ϖ • (⊤ : Submodule R L'))) ≃ₗ[R] (W₂ × W₁),
            IsEquivariantEquiv (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) (blockExtRep c) Φ) :
    ∃ st' : RibetChainNode ϖ ρ ρW₁ ρW₂, st'.A = st.B ∧ st'.m = st.m + 1 := by
  let L' := st.B
  let Q' := L' ⧸ (ϖ • (⊤ : Submodule R L'))
  let ρL' := modUniformizerRep ϖ (subrepOfStable ρ L' st.hB)
  have hpow_L' : (ϖ ^ (st.m + 1)) • (⊤ : Submodule R (Fin n → R)) ≤ L' := by
    rw [pow_succ', mul_smul]
    exact le_trans (Submodule.map_mono st.hpow) st.hϖA
  obtain ⟨K_sub, hK_stable, eK, eQ, heK_eq, heQ_eq, hα₁_ker⟩ :=
    ribetChainSubquotEquivs hϖ ρ ρW₁ ρW₂ st
  have hQ'_ann : ∀ q : Q', ϖ • q = 0 := fun q ↦ by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    change Submodule.Quotient.mk (ϖ • b) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.smul_mem_pointwise_smul b ϖ ⊤ trivial)
  obtain ⟨σ, hσ⟩ := exists_rLinear_section_of_irreducible hϖ hQ'_ann K_sub
  obtain ⟨c, Φ, hΦ_eq, hsplit_iff⟩ := blockExtRep_of_linear_section
    ρL' K_sub hK_stable σ hσ ρW₂ ρW₁ eK heK_eq eQ heQ_eq
  have h_must_split : ∃ s : (Q' ⧸ K_sub) →ₗ[R] Q',
      K_sub.mkQ.comp s = LinearMap.id ∧
        ∀ g : G, (ρL' g).comp s = s.comp (quotRepOfStable ρL' K_sub hK_stable g) := by
    rcases h_all_split L' (st.m + 1) st.hB K_sub hK_stable hpow_L'
      (nonempty_basis_fin_of_pow_smul_top_le hϖ.ne_zero hpow_L')
      ⟨eK, eQ, heK_eq, heQ_eq⟩ with hs | hno
    · exact hs
    · rcases hno c with hc0 | hnoΦ
      · exact hsplit_iff.mp hc0
      · exact False.elim (hnoΦ ⟨Φ, hΦ_eq⟩)
  obtain ⟨s, hs_id, hs_eq⟩ := h_must_split
  exact ribetChainNextNode ρ ρW₁ ρW₂ st hpow_L' K_sub hK_stable eK eQ heK_eq heQ_eq hα₁_ker
    s hs_id hs_eq

/-- **Ribet's Non-Semisimple Lattice Theorem** (Ribet 1976, Proposition 2.1,
`\label{thm:re-ribet-lattice}`): over an adically complete DVR $R$ with uniformizer $\varpi$ and
fraction field $K$, if $\rho$ on $R^n \subset K^n$ is irreducible over $K$ and $R^n / \varpi R^n$
admits a proper nonzero $G$-stable submodule $W_1$, then some $G$-stable full free rank-$n$
$R$-sublattice $L' \le R^n$ realizes a non-split reversed extension of $W_1$ by
$(R^n / \varpi R^n) / W_1$ with a nonzero class in `ExtOneSpace`. -/
theorem ribet_nonsplit_lattice_extension {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G] {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ : G →* ((Fin n → R) →ₗ[R] (Fin n → R)))
    (ρK : G →* ((Fin n → K) →ₗ[K] (Fin n → K)))
    (hcompat : ∀ g : G, ∀ x : Fin n → R,
      ρK g (fun i ↦ algebraMap R K (x i)) = fun i ↦ algebraMap R K (ρ g x i))
    (hirr : IsIrreducibleRep ρK)
    (W₁ : Submodule R ((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))))
    (hW₁_st : IsGStable (modUniformizerRep ϖ ρ) W₁)
    (hW₁_bot : ⊥ < W₁) (hW₁_top : W₁ < ⊤) :
    let ρW₁ := subrepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st
    let ρW₂ := quotRepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st
    ∃ (L' : Submodule R (Fin n → R)) (m : ℕ) (hL' : IsGStable ρ L')
      (K_sub : Submodule R (L' ⧸ (ϖ • (⊤ : Submodule R L'))))
      (hK : IsGStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) K_sub),
      (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ L' ∧
        Nonempty (Module.Basis (Fin n) R L') ∧
        (∃ (eK : K_sub ≃ₗ[R] (((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))) ⧸ W₁))
            (eQ : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) ≃ₗ[R] W₁),
          IsEquivariantEquiv (subrepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
              K_sub hK) ρW₂ eK ∧
            IsEquivariantEquiv (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
              K_sub hK) ρW₁ eQ) ∧
        (¬ ∃ s : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) →ₗ[R]
              (L' ⧸ (ϖ • (⊤ : Submodule R L'))),
            K_sub.mkQ.comp s = LinearMap.id ∧
              ∀ g : G, (modUniformizerRep ϖ (subrepOfStable ρ L' hL') g).comp s =
                s.comp (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
                  K_sub hK g)) ∧
        (∃ c : ExtCocycle R G ρW₂ ρW₁, extOneClass c ≠ 0 ∧
          ∃ Φ : (L' ⧸ (ϖ • (⊤ : Submodule R L'))) ≃ₗ[R]
              ((((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))) ⧸ W₁) × W₁),
            IsEquivariantEquiv (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
              (blockExtRep c) Φ) := by
  classical
  let M := Fin n → R
  let ρW₁ := subrepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st
  let ρW₂ := quotRepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st
  by_contra h_all
  have h_all_or : ∀ (L' : Submodule R M) (m : ℕ) (hL' : IsGStable ρ L')
      (K_sub : Submodule R (L' ⧸ (ϖ • (⊤ : Submodule R L'))))
      (hK : IsGStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) K_sub),
      (ϖ ^ m) • (⊤ : Submodule R M) ≤ L' → Nonempty (Module.Basis (Fin n) R L') →
      (∃ (eK : K_sub ≃ₗ[R] (((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R M))) ⧸ W₁))
          (eQ : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) ≃ₗ[R] W₁),
        IsEquivariantEquiv (subrepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
            K_sub hK) ρW₂ eK ∧
          IsEquivariantEquiv (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
            K_sub hK) ρW₁ eQ) →
      (∃ s : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) →ₗ[R]
          (L' ⧸ (ϖ • (⊤ : Submodule R L'))),
        K_sub.mkQ.comp s = LinearMap.id ∧
          ∀ g : G, (modUniformizerRep ϖ (subrepOfStable ρ L' hL') g).comp s =
            s.comp (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) K_sub hK g)) ∨
        ∀ c : ExtCocycle R G ρW₂ ρW₁, extOneClass c = 0 ∨
          ¬ ∃ Φ : (L' ⧸ (ϖ • (⊤ : Submodule R L'))) ≃ₗ[R]
              ((((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R M))) ⧸ W₁) × W₁),
            IsEquivariantEquiv (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
              (blockExtRep c) Φ := by
    intro L' m hL' K_sub hK hpow hbas hev
    by_cases hs : ∃ s : ((L' ⧸ (ϖ • (⊤ : Submodule R L'))) ⧸ K_sub) →ₗ[R]
        (L' ⧸ (ϖ • (⊤ : Submodule R L'))),
        K_sub.mkQ.comp s = LinearMap.id ∧
          ∀ g : G, (modUniformizerRep ϖ (subrepOfStable ρ L' hL') g).comp s =
            s.comp (quotRepOfStable (modUniformizerRep ϖ (subrepOfStable ρ L' hL')) K_sub hK g)
    · exact Or.inl hs
    · refine Or.inr fun c ↦ ?_
      by_cases hc0 : extOneClass c = 0
      · exact Or.inl hc0
      · exact Or.inr fun hΦ ↦ h_all ⟨L', m, hL', K_sub, hK, hpow, hbas, hev, hs, c, hc0, hΦ⟩
  let hstep := fun st ↦ ribetChainStep hϖ ρ ρW₁ ρW₂ st h_all_or
  let chain : ℕ → RibetChainNode ϖ ρ ρW₁ ρW₂ :=
    Nat.rec (ribetChainZero ϖ ρ W₁ hW₁_st) (fun _ st ↦ (hstep st).choose)
  have hchain_A : ∀ m : ℕ, (chain (m + 1)).A = (chain m).B := fun m ↦
    (hstep (chain m)).choose_spec.1
  have hchain_m : ∀ m : ℕ, (chain m).m = m := fun m ↦ by
    induction m with
    | zero => rfl
    | succ m ih => rw [(hstep (chain m)).choose_spec.2, ih]
  have hB_anti : ∀ m : ℕ, (chain (m + 1)).B ≤ (chain m).B := fun m ↦
    hchain_A m ▸ (chain (m + 1)).hBA
  have hB_sup : ∀ m : ℕ,
      (chain (m + 1)).B ⊔ (ϖ ^ (m + 1)) • (⊤ : Submodule R M) = (chain m).B := fun m ↦ by
    have hs := (chain (m + 1)).hsum
    rwa [hchain_m (m + 1), hchain_A m] at hs
  obtain ⟨w₁_nz, hw₁_mem, hw₁_ne⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (bot_lt_iff_ne_bot.mp hW₁_bot)
  obtain ⟨x₀, hx₀_mk⟩ := Submodule.mkQ_surjective _ w₁_nz
  have hx₀_B₀ : x₀ ∈ (chain 0).B := by
    change Submodule.mkQ _ x₀ ∈ W₁
    rwa [hx₀_mk]
  have hx₀_not_ϖ : x₀ ∉ ϖ • (⊤ : Submodule R M) := fun hxϖ ↦
    hw₁_ne (by
      rw [← hx₀_mk]
      exact (Submodule.Quotient.mk_eq_zero _).mpr hxϖ)
  have hstep_lift : ∀ (m : ℕ) (x : M), x ∈ (chain m).B →
      ∃ y : M, y ∈ (chain (m + 1)).B ∧ x - y ∈ (ϖ ^ (m + 1)) • (⊤ : Submodule R M) := by
    intro m x hx
    rw [← hB_sup m] at hx
    rcases Submodule.mem_sup.mp hx with ⟨y, hy, z, hz, rfl⟩
    exact ⟨y, hy, (add_sub_cancel_left y z).symm ▸ hz⟩
  let seqPair : ∀ m : ℕ, { x : M // x ∈ (chain m).B } :=
    Nat.rec ⟨x₀, hx₀_B₀⟩ (fun m p ↦
      ⟨(hstep_lift m p.1 p.2).choose, (hstep_lift m p.1 p.2).choose_spec.1⟩)
  have hseq_diff : ∀ m : ℕ,
      (seqPair m).1 - (seqPair (m + 1)).1 ∈ (ϖ ^ (m + 1)) • (⊤ : Submodule R M) := fun m ↦
    (hstep_lift m (seqPair m).1 (seqPair m).2).choose_spec.2
  have hmax_eq : IsLocalRing.maximalIdeal R = Ideal.span {ϖ} := hϖ.maximalIdeal_eq
  have hcoord_cauchy : ∀ (i : Fin n) {m d : ℕ}, m ≤ d →
      (seqPair m).1 i - (seqPair d).1 i ∈ (IsLocalRing.maximalIdeal R) ^ m := by
    intro i m d hmd
    induction d, hmd using Nat.le_induction with
    | base =>
      rw [sub_self]
      exact Submodule.zero_mem _
    | succ d hmd ih =>
      have hsplit : (seqPair m).1 i - (seqPair (d + 1)).1 i =
          ((seqPair m).1 i - (seqPair d).1 i) + ((seqPair d).1 i - (seqPair (d + 1)).1 i) := by
        ring
      rw [hsplit]
      refine Ideal.add_mem _ ih (Ideal.pow_le_pow_right (Nat.le_succ_of_le hmd) ?_)
      rw [hmax_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      rcases (Submodule.mem_smul_pointwise_iff_exists _ (ϖ ^ (d + 1)) ⊤).mp (hseq_diff d) with
        ⟨u, _, hu⟩
      exact ⟨u i, (congrFun hu i).symm⟩
  have hex_lim : ∀ i : Fin n, ∃ L_i : R, ∀ d : ℕ,
      (seqPair d).1 i - L_i ∈ (IsLocalRing.maximalIdeal R) ^ d := fun i ↦ by
    have hcau : ∀ {m d : ℕ}, m ≤ d → (seqPair m).1 i ≡ (seqPair d).1 i
        [SMOD ((IsLocalRing.maximalIdeal R) ^ m • ⊤ : Submodule R R)] := fun hmd ↦ by
      rw [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one]
      exact hcoord_cauchy i hmd
    obtain ⟨L_i, hL_i⟩ := IsPrecomplete.prec (inferInstance :
      IsPrecomplete (IsLocalRing.maximalIdeal R) R) hcau
    refine ⟨L_i, fun d ↦ ?_⟩
    have hd := hL_i d
    rwa [SModEq.sub_mem, ← Ideal.one_eq_top, smul_eq_mul, mul_one] at hd
  let x_inf : M := fun i ↦ (hex_lim i).choose
  have hx_inf_diff : ∀ d : ℕ, (seqPair d).1 - x_inf ∈ (ϖ ^ d) • (⊤ : Submodule R M) := fun d ↦ by
    have hdiv : ∀ i : Fin n, ∃ u_i : R, ϖ ^ d * u_i = (seqPair d).1 i - x_inf i := fun i ↦ by
      have hi : (seqPair d).1 i - x_inf i ∈ (IsLocalRing.maximalIdeal R) ^ d :=
        (hex_lim i).choose_spec d
      rw [hmax_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hi
      exact ⟨hi.choose, hi.choose_spec.symm⟩
    exact (Submodule.mem_smul_pointwise_iff_exists _ (ϖ ^ d) ⊤).mpr
      ⟨fun i ↦ (hdiv i).choose, trivial, funext fun i ↦ (hdiv i).choose_spec⟩
  let L_inf : Submodule R M := ⨅ m : ℕ, (chain m).B
  have hL_inf_st : IsGStable ρ L_inf := isGStable_iff.mpr fun g x hx ↦
    (Submodule.mem_iInf _).mpr fun m ↦
      isGStable_iff.mp (chain m).hB g x ((Submodule.mem_iInf _).mp hx m)
  have hx_inf_mem : x_inf ∈ L_inf := (Submodule.mem_iInf _).mpr fun m ↦ by
    have h1 : (seqPair (m + 1)).1 ∈ (chain m).B := hB_anti m (seqPair (m + 1)).2
    have h2 : (seqPair (m + 1)).1 - x_inf ∈ (chain m).B := by
      have hpow_m : (ϖ ^ (m + 1)) • (⊤ : Submodule R M) ≤ (chain m).B := by
        rw [← hB_sup m]
        exact le_sup_right
      exact hpow_m (hx_inf_diff (m + 1))
    have hsub : x_inf = (seqPair (m + 1)).1 - ((seqPair (m + 1)).1 - x_inf) := by abel
    rw [hsub]
    exact (chain m).B.sub_mem h1 h2
  have hx_inf_ne : x_inf ≠ 0 := fun h0 ↦ by
    have hd0 : x₀ - (seqPair 1).1 ∈ ϖ • (⊤ : Submodule R M) := by
      have h0d := hseq_diff 0
      rw [pow_one] at h0d
      exact h0d
    have hd1 : (seqPair 1).1 ∈ ϖ • (⊤ : Submodule R M) := by
      have hd1' := hx_inf_diff 1
      rwa [h0, sub_zero, pow_one] at hd1'
    have hx₀_eq : x₀ = (x₀ - (seqPair 1).1) + (seqPair 1).1 := by abel
    exact hx₀_not_ϖ (hx₀_eq ▸ (ϖ • (⊤ : Submodule R M)).add_mem hd0 hd1)
  let ι : M →+ (Fin n → K) :=
    { toFun := fun x i ↦ algebraMap R K (x i)
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun x y ↦ funext fun i ↦ map_add _ (x i) (y i) }
  have hsm_ι : ∀ (r : R) (y : M), ι (r • y) = algebraMap R K r • ι y := fun r y ↦ by
    ext i
    change algebraMap R K (r * y i) = algebraMap R K r * algebraMap R K (y i)
    exact map_mul _ r (y i)
  have hι_inj : Function.Injective ι := fun x y hxy ↦
    funext fun i ↦ IsFractionRing.injective R K (congrFun hxy i)
  let U_K : Submodule K (Fin n → K) := Submodule.span K (ι '' (L_inf : Set M))
  have hU_st : IsGStable ρK U_K := fun g ↦ by
    rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    change ρK g (fun i ↦ algebraMap R K (x i)) ∈ U_K
    rw [hcompat g x]
    exact Submodule.subset_span ⟨ρ g x, isGStable_iff.mp hL_inf_st g x hx, rfl⟩
  have hU_ne_bot : U_K ≠ ⊥ := fun hbot ↦ by
    have hm : ι x_inf ∈ U_K := Submodule.subset_span ⟨x_inf, hx_inf_mem, rfl⟩
    rw [hbot, Submodule.mem_bot] at hm
    exact hx_inf_ne (hι_inj (hm.trans ι.map_zero.symm))
  have hU_top : U_K = ⊤ := (hirr.2 U_K hU_st).resolve_left hU_ne_bot
  have hclear : ∀ v ∈ U_K, ∃ d : R, d ≠ 0 ∧ ∃ y ∈ L_inf, (algebraMap R K d) • v = ι y := by
    intro v hv
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨1, one_ne_zero, y, hy, by simp⟩
    · exact ⟨1, one_ne_zero, 0, L_inf.zero_mem, by simp⟩
    · rintro v₁ v₂ _ _ ⟨d₁, hd₁, y₁, hy₁, h₁⟩ ⟨d₂, hd₂, y₂, hy₂, h₂⟩
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • y₁ + d₁ • y₂,
        L_inf.add_mem (L_inf.smul_mem d₂ hy₁) (L_inf.smul_mem d₁ hy₂), ?_⟩
      rw [smul_add, map_mul, mul_comm (algebraMap R K d₁), mul_smul, h₁,
        mul_comm (algebraMap R K d₂), mul_smul, h₂, map_add, hsm_ι, hsm_ι]
    · rintro c v₁ _ ⟨d₁, hd₁, y₁, hy₁, h₁⟩
      obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) c
      have hb0 : (b : R) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
      have hbK : algebraMap R K (b : R) ≠ 0 :=
        fun h0 ↦ hb0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))
      refine ⟨(b : R) * d₁, mul_ne_zero hb0 hd₁, a • y₁, L_inf.smul_mem a hy₁, ?_⟩
      have hscalar :
          algebraMap R K ((b : R) * d₁) * (algebraMap R K a / algebraMap R K (b : R)) =
            algebraMap R K a * algebraMap R K d₁ := by
        rw [map_mul, mul_right_comm, mul_div_cancel₀ _ hbK]
      rw [smul_smul, hscalar, ← smul_smul, h₁, hsm_ι]
  have hbasis_clear : ∀ j : Fin n, ∃ d : R, d ≠ 0 ∧ d • Pi.single j (1 : R) ∈ L_inf := fun j ↦ by
    obtain ⟨d, hd, y, hy, hdy⟩ := hclear (Pi.single j (1 : K)) (hU_top.symm ▸ trivial)
    refine ⟨d, hd, ?_⟩
    have heq : ι (d • Pi.single j (1 : R)) = ι y := by
      rw [← hdy]
      ext i
      change algebraMap R K ((d • Pi.single j (1 : R)) i) =
        algebraMap R K d * ((Pi.single j (1 : K) : Fin n → K) i)
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    rwa [hι_inj heq]
  let D : R := ∏ j : Fin n, (hbasis_clear j).choose
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hbasis_clear j).choose_spec.1
  have hD_top : D • (⊤ : Submodule R M) ≤ L_inf := by
    intro x hx
    rcases (Submodule.mem_smul_pointwise_iff_exists x D ⊤).mp hx with ⟨y, _, rfl⟩
    have hy_sum : D • y = ∑ j : Fin n, y j • (D • Pi.single j (1 : R)) := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Pi.single_apply, mul_ite, mul_zero,
        mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      exact mul_comm D (y i)
    rw [hy_sum]
    refine L_inf.sum_mem fun j _ ↦ L_inf.smul_mem (y j) ?_
    obtain ⟨q_j, hq_j⟩ := Finset.dvd_prod_of_mem (fun k : Fin n ↦ (hbasis_clear k).choose)
      (Finset.mem_univ j)
    have hDq : D = q_j * (hbasis_clear j).choose := by
      dsimp only [D]
      rw [hq_j, mul_comm]
    rw [hDq, mul_smul]
    exact L_inf.smul_mem q_j (hbasis_clear j).choose_spec.2
  obtain ⟨M_exp, u_unit, hDu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hD_ne hϖ
  have hpow_succ_B : (ϖ ^ (M_exp + 1)) • (⊤ : Submodule R M) ≤ (chain (M_exp + 1)).B := by
    refine le_trans (fun x hx ↦ ?_) (iInf_le (fun m ↦ (chain m).B) (M_exp + 1))
    rcases (Submodule.mem_smul_pointwise_iff_exists x (ϖ ^ (M_exp + 1)) ⊤).mp hx with ⟨y, _, rfl⟩
    have hϖD : ϖ ^ M_exp = (↑u_unit⁻¹ : R) * D := by rw [hDu, ← mul_assoc, Units.inv_mul, one_mul]
    rw [pow_succ', mul_smul, hϖD, mul_comm, mul_smul]
    exact L_inf.smul_mem ϖ (hD_top (Submodule.smul_mem_pointwise_smul _ D ⊤ trivial))
  have hBM_eq : (chain M_exp).B = (chain (M_exp + 1)).B := by
    rw [← hB_sup M_exp, sup_eq_left.mpr hpow_succ_B]
  obtain ⟨w₁_out, _, hw₁_not_mem⟩ := IsConcreteLE.exists_of_lt hW₁_top
  have hw₂_ne : W₁.mkQ w₁_out ≠ 0 := fun h0 ↦ hw₁_not_mem ((Submodule.Quotient.mk_eq_zero W₁).mp h0)
  obtain ⟨a_pre, ha_pre⟩ := (chain (M_exp + 1)).hf₂_surj (W₁.mkQ w₁_out)
  have ha_ker : a_pre ∈ LinearMap.ker (chain (M_exp + 1)).f₂ := by
    rw [(chain (M_exp + 1)).hf₂_ker, Submodule.mem_comap, Submodule.coe_subtype, ← hBM_eq,
      ← hchain_A M_exp]
    exact a_pre.2
  rw [LinearMap.mem_ker, ha_pre] at ha_ker
  exact hw₂_ne ha_ker

/-- Matrix specialization of Ribet's Non-Semisimple Lattice Theorem for
$\rho_{\mathrm{int}} : G \to \mathrm{GL}_n(R)$ (`\label{thm:re-ribet-lattice}`). -/
theorem ribet_nonsplit_lattice_gl {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G] {n : ℕ} {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ_int : G →* Matrix.GeneralLinearGroup (Fin n) R)
    (hirr : IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int)))
    (W₁ : Submodule R ((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))))
    (hW₁_st : IsGStable (modUniformizerRep ϖ (matGLToLinRep ρ_int)) W₁)
    (hW₁_bot : ⊥ < W₁) (hW₁_top : W₁ < ⊤) :
    let ρ := matGLToLinRep ρ_int
    let ρW₁ := subrepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st
    let ρW₂ := quotRepOfStable (modUniformizerRep ϖ ρ) W₁ hW₁_st
    ∃ (L' : Submodule R (Fin n → R)) (m : ℕ) (hL' : IsGStable ρ L'),
      (ϖ ^ m) • (⊤ : Submodule R (Fin n → R)) ≤ L' ∧
        Nonempty (Module.Basis (Fin n) R L') ∧
        ∃ c : ExtCocycle R G ρW₂ ρW₁, extOneClass c ≠ 0 ∧
          ∃ Φ : (L' ⧸ (ϖ • (⊤ : Submodule R L'))) ≃ₗ[R]
              ((((Fin n → R) ⧸ (ϖ • (⊤ : Submodule R (Fin n → R)))) ⧸ W₁) × W₁),
            IsEquivariantEquiv (modUniformizerRep ϖ (subrepOfStable ρ L' hL'))
              (blockExtRep c) Φ := by
  have hcompat : ∀ g : G, ∀ x : Fin n → R,
      matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int) g (fun i ↦ algebraMap R K (x i)) =
        fun i ↦ algebraMap R K (matGLToLinRep ρ_int g x i) := fun g x ↦ by
    ext i
    simp [matGLToLinRep_apply, coe_mapGLHom_apply, Matrix.mulVec, dotProduct, map_sum, map_mul]
  obtain ⟨L', m, hL', _, _, hpow, hbas, _, _, hc⟩ :=
    ribet_nonsplit_lattice_extension hϖ (matGLToLinRep ρ_int)
      (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int))
      hcompat hirr W₁ hW₁_st hW₁_bot hW₁_top
  exact ⟨L', m, hL', hpow, hbas, hc⟩

private def charLinRepRestrict {R G : Type*} [CommRing R] [Group G] (I : Ideal R)
    (χ : G →* (R ⧸ I)ˣ) : G →* ((R ⧸ I) →ₗ[R] (R ⧸ I)) where
  toFun g := (charLinRep χ g).restrictScalars R
  map_one' := LinearMap.ext fun x ↦ by simp
  map_mul' g h := LinearMap.ext fun x ↦ by
    change (χ (g * h) : R ⧸ I) * x = (χ g : R ⧸ I) * ((χ h : R ⧸ I) * x)
    rw [map_mul, Units.val_mul, mul_assoc]

@[simp]
private lemma charLinRepRestrict_apply {R G : Type*} [CommRing R] [Group G] (I : Ideal R)
    (χ : G →* (R ⧸ I)ˣ) (g : G) (x : R ⧸ I) :
    charLinRepRestrict I χ g x = (χ g : R ⧸ I) * x := rfl

private lemma charExt_of_rLinear_ext {R G U₁ U₂ Q' : Type*} [CommRing R] [Group G]
    [AddCommGroup U₁] [Module R U₁] [AddCommGroup U₂] [Module R U₂]
    [AddCommGroup Q'] [Module R Q']
    (I : Ideal R) (χ₁ χ₂ : G →* (R ⧸ I)ˣ)
    (ρU₁ : G →* (U₁ →ₗ[R] U₁)) (ρU₂ : G →* (U₂ →ₗ[R] U₂)) (ρQ' : G →* (Q' →ₗ[R] Q'))
    (e₁ : U₁ ≃ₗ[R] (R ⧸ I)) (he₁_eq : IsEquivariantEquiv ρU₁ (charLinRepRestrict I χ₁) e₁)
    (e₂ : U₂ ≃ₗ[R] (R ⧸ I)) (he₂_eq : IsEquivariantEquiv ρU₂ (charLinRepRestrict I χ₂) e₂)
    (c₀ : ExtCocycle R G ρU₂ ρU₁) (hc₀_ne : extOneClass c₀ ≠ 0)
    (Φ : Q' ≃ₗ[R] (U₂ × U₁)) (hΦ : IsEquivariantEquiv ρQ' (blockExtRep c₀) Φ) :
    ∃ c : CharExtCocycle (R ⧸ I) G χ₂ χ₁, charExtOneClass c ≠ 0 ∧
      ∃ Ψ : Q' ≃ₗ[R] ((R ⧸ I) × (R ⧸ I)),
        ∀ g : G, ∀ q : Q',
          Ψ (ρQ' g q) = blockExtRep (charToExtCocycle χ₂ χ₁ c) g (Ψ q) := by
  let k := R ⧸ I
  have hrlin_mul : ∀ f : k →ₗ[R] k, ∀ x : k, f x = f 1 * x := fun f x ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hsm := f.map_smul r 1
    have hrk : r • (1 : k) = Ideal.Quotient.mk I r := by
      rw [← algebraMap_smul k r (1 : k), smul_eq_mul, mul_one]
      rfl
    have hrk2 : r • f 1 = Ideal.Quotient.mk I r * f 1 := by
      rw [← algebraMap_smul k r (f 1), smul_eq_mul]
      rfl
    rw [hrk, hrk2, mul_comm] at hsm
    exact hsm
  have hex_bfn : ∃ b_fn : G → k, ∀ g : G, ∀ w : U₁, e₂ (c₀.1 g w) = b_fn g * e₁ w := by
    let fR : G → (k →ₗ[R] k) := fun g ↦ e₂.toLinearMap.comp ((c₀.1 g).comp e₁.symm.toLinearMap)
    exact ⟨fun g ↦ fR g 1, fun g w ↦
      (congrArg (fun z ↦ e₂ (c₀.1 g z)) (e₁.symm_apply_apply w).symm).trans
        (hrlin_mul (fR g) (e₁ w))⟩
  obtain ⟨b_fn, hfw⟩ := hex_bfn
  have hfw_one : ∀ g : G, e₂ (c₀.1 g (e₁.symm 1)) = b_fn g := fun g ↦ by
    rw [hfw g (e₁.symm 1), e₁.apply_symm_apply, mul_one]
  let c_char : CharExtCocycle k G χ₂ χ₁ :=
    ⟨b_fn, fun g h ↦ by
      have hcgh := congrArg e₂ (LinearMap.congr_fun (c₀.2 g h) (e₁.symm 1))
      have he₂_step : e₂ (ρU₂ g (c₀.1 h (e₁.symm 1))) = (χ₂ g : k) * b_fn h := by
        rw [he₂_eq g, charLinRepRestrict_apply, hfw_one h]
      have he₁_step : e₂ (c₀.1 g (ρU₁ h (e₁.symm 1))) = b_fn g * (χ₁ h : k) := by
        rw [hfw g]
        exact congrArg (b_fn g * ·)
          ((he₁_eq h (e₁.symm 1)).trans
            (by rw [charLinRepRestrict_apply, e₁.apply_symm_apply, mul_one]))
      rw [hfw_one (g * h), LinearMap.add_apply, map_add, LinearMap.comp_apply,
        LinearMap.comp_apply, he₂_step, he₁_step] at hcgh
      exact hcgh⟩
  have hc_char_ne : charExtOneClass c_char ≠ 0 := by
    intro h0
    rw [charExtOneClass_eq_zero_iff, mem_charExtCoboundary_iff] at h0
    rcases h0 with ⟨a, ha⟩
    apply hc₀_ne
    rw [extOneClass_eq_zero_iff, mem_extCoboundary_iff]
    let uK : k →ₗ[R] k := (LinearMap.lsmul k k a).restrictScalars R
    refine ⟨e₂.symm.toLinearMap.comp (uK.comp e₁.toLinearMap), Subtype.ext (funext fun g ↦ ?_)⟩
    refine LinearMap.ext fun w ↦ e₂.injective ?_
    have hag : a * ((χ₁ g : k) - (χ₂ g : k)) = b_fn g := congrFun (congrArg Subtype.val ha) g
    have hlhs_sub :
        e₂ (((ExtCoboundaryMap R G ρU₂ ρU₁
          (e₂.symm.toLinearMap.comp (uK.comp e₁.toLinearMap))).1 g) w) =
          a * ((χ₁ g : k) * e₁ w) - (χ₂ g : k) * (a * e₁ w) := by
      rw [extCoboundaryMap_apply, LinearMap.sub_apply, map_sub]
      have ht1 : e₂ ((e₂.symm.toLinearMap.comp (uK.comp e₁.toLinearMap)).comp (ρU₁ g) w) =
          a * ((χ₁ g : k) * e₁ w) := by
        change e₂ (e₂.symm (a * e₁ (ρU₁ g w))) = _
        rw [e₂.apply_symm_apply, he₁_eq g w, charLinRepRestrict_apply]
      have ht2 : e₂ ((ρU₂ g).comp (e₂.symm.toLinearMap.comp (uK.comp e₁.toLinearMap)) w) =
          (χ₂ g : k) * (a * e₁ w) := by
        change e₂ (ρU₂ g (e₂.symm (a * e₁ w))) = _
        rw [he₂_eq g, charLinRepRestrict_apply, e₂.apply_symm_apply]
      rw [ht1, ht2]
    have hring : a * ((χ₁ g : k) * e₁ w) - (χ₂ g : k) * (a * e₁ w) = b_fn g * e₁ w := by
      rw [← hag]
      ring
    exact hlhs_sub.trans (hring.trans (hfw g w).symm)
  let Ψ : Q' ≃ₗ[R] (k × k) := Φ.trans (e₂.prodCongr e₁)
  refine ⟨c_char, hc_char_ne, Ψ, fun g q ↦ ?_⟩
  change (e₂ (Φ (ρQ' g q)).1, e₁ (Φ (ρQ' g q)).2) =
    ((χ₂ g : k) * e₂ (Φ q).1 + b_fn g * e₁ (Φ q).2, (χ₁ g : k) * e₁ (Φ q).2)
  rw [hΦ g q]
  refine Prod.ext ?_ ?_
  · change e₂ (ρU₂ g (Φ q).1 + c₀.1 g (Φ q).2) = _
    rw [map_add, he₂_eq g (Φ q).1, charLinRepRestrict_apply, hfw g (Φ q).2]
  · change e₁ (ρU₁ g (Φ q).2) = _
    rw [he₁_eq g (Φ q).2, charLinRepRestrict_apply]

private lemma ribet_single_char_branch {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G] {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ_int : G →* Matrix.GeneralLinearGroup (Fin 2) R)
    (hirr : IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int)))
    (χ₁ χ₂ : G →* (R ⧸ Ideal.span {ϖ})ˣ)
    (Φ₀ : ((Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))) ≃ₗ[R]
      ((R ⧸ Ideal.span {ϖ}) × (R ⧸ Ideal.span {ϖ})))
    (hΦ₀ : ∀ g : G, ∀ q, Φ₀ (modUniformizerRep ϖ (matGLToLinRep ρ_int) g q) =
      ((χ₁ g : R ⧸ Ideal.span {ϖ}) * (Φ₀ q).1, (χ₂ g : R ⧸ Ideal.span {ϖ}) * (Φ₀ q).2)) :
    let k := R ⧸ Ideal.span {ϖ}
    let ρ := matGLToLinRep ρ_int
    ∃ (L' : Submodule R (Fin 2 → R)) (m : ℕ) (hL' : IsGStable ρ L'),
      (ϖ ^ m) • (⊤ : Submodule R (Fin 2 → R)) ≤ L' ∧
        Nonempty (Module.Basis (Fin 2) R L') ∧
        ∃ c : CharExtCocycle k G χ₂ χ₁, charExtOneClass c ≠ 0 ∧
          ∃ Ψ : (L' ⧸ (ϖ • (⊤ : Submodule R L'))) ≃ₗ[R] (k × k),
            ∀ g : G, ∀ q, Ψ (modUniformizerRep ϖ (subrepOfStable ρ L' hL') g q) =
              blockExtRep (charToExtCocycle χ₂ χ₁ c) g (Ψ q) := by
  let I := Ideal.span {ϖ}
  let k := R ⧸ I
  have hmax : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hϖ
  let hk_nt : Nontrivial k := Ideal.Quotient.nontrivial_iff.mpr (ne_of_lt hmax.ne_top.lt_top)
  let ρ := matGLToLinRep ρ_int
  let ρ₀ := modUniformizerRep ϖ ρ
  let π₂ : ((Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))) →ₗ[R] k :=
    (LinearMap.snd R k k).comp Φ₀.toLinearMap
  let W₁ : Submodule R ((Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))) := LinearMap.ker π₂
  have hW₁_st : IsGStable ρ₀ W₁ := isGStable_iff.mpr fun g x hx ↦ by
    change (Φ₀ (ρ₀ g x)).2 = 0
    have hx0 : (Φ₀ x).2 = 0 := hx
    rw [hΦ₀ g x, hx0, mul_zero]
  have hW₁_bot : ⊥ < W₁ := by
    refine bot_lt_iff_ne_bot.mpr fun hbot ↦ ?_
    have hm : Φ₀.symm (1, 0) ∈ W₁ := by
      change (Φ₀ (Φ₀.symm (1, 0))).2 = 0
      rw [Φ₀.apply_symm_apply]
    have h0 : Φ₀.symm (1, 0) = 0 := (Submodule.mem_bot R).mp (hbot ▸ hm)
    have h10 : ((1 : k), (0 : k)) = 0 := by rw [← Φ₀.apply_symm_apply (1, 0), h0, map_zero]
    exact one_ne_zero (congrArg Prod.fst h10)
  have hW₁_top : W₁ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hmem : Φ₀.symm (0, 1) ∈ W₁ := htop.symm ▸ trivial
    change (Φ₀ (Φ₀.symm (0, 1))).2 = 0 at hmem
    rw [Φ₀.apply_symm_apply] at hmem
    exact one_ne_zero hmem
  obtain ⟨L', m, hL', hpow, hbas, c₀, hc₀_ne, Φ, hΦ⟩ :=
    ribet_nonsplit_lattice_gl hϖ ρ_int hirr W₁ hW₁_st hW₁_bot hW₁_top
  let e₁ : W₁ ≃ₗ[R] k :=
    { toFun := fun w ↦ (Φ₀ w.1).1
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp
      invFun := fun a ↦ ⟨Φ₀.symm (a, 0), by
        change (Φ₀ (Φ₀.symm (a, 0))).2 = 0
        rw [Φ₀.apply_symm_apply]⟩
      left_inv := fun w ↦ Subtype.ext (Φ₀.injective (by
        have hw2 : (Φ₀ w.1).2 = 0 := w.2
        rw [Φ₀.apply_symm_apply]
        exact Prod.ext rfl hw2.symm))
      right_inv := fun a ↦ by
        dsimp only
        rw [Φ₀.apply_symm_apply] }
  have he₁_eq : IsEquivariantEquiv (subrepOfStable ρ₀ W₁ hW₁_st) (charLinRepRestrict I χ₁) e₁ :=
    fun g w ↦ by
      change (Φ₀ (ρ₀ g w.1)).1 = (χ₁ g : k) * (Φ₀ w.1).1
      rw [hΦ₀ g w.1]
  have hπ₂_surj : Function.Surjective π₂ := fun b ↦
    ⟨Φ₀.symm (0, b), by
      change (Φ₀ (Φ₀.symm (0, b))).2 = b
      rw [Φ₀.apply_symm_apply]⟩
  let e₂ : (((Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))) ⧸ W₁) ≃ₗ[R] k :=
    LinearMap.quotKerEquivOfSurjective π₂ hπ₂_surj
  have he₂_eq : IsEquivariantEquiv (quotRepOfStable ρ₀ W₁ hW₁_st) (charLinRepRestrict I χ₂) e₂ :=
    fun g u ↦ by
      obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective W₁ u
      change (Φ₀ (ρ₀ g q)).2 = (χ₂ g : k) * (Φ₀ q).2
      rw [hΦ₀ g q]
  exact ⟨L', m, hL', hpow, hbas, charExt_of_rLinear_ext I χ₁ χ₂ _ _ _ e₁ he₁_eq e₂ he₂_eq
    c₀ hc₀_ne Φ hΦ⟩

/-- **Two-Dimensional Dual Character Lattice Corollary** (`\label{cor:re-dual-char-lattices}`):
when $n = 2$, $\rho_{\mathrm{int}} : G \to \mathrm{GL}_2(R)$ is irreducible over $K$, and
$R^2 / \varpi R^2 \simeq \chi_1 \oplus \chi_2$, there exist $G$-stable full free rank-$2$
sublattices $L'$ and $L''$ realizing nonzero classes in both `CharExtOneSpace k G χ₂ χ₁` and
`CharExtOneSpace k G χ₁ χ₂`. -/
theorem ribet_nonsplit_dual_char_lattices_fin_two {R K G : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Group G] {ϖ : R} (hϖ : Irreducible ϖ)
    (ρ_int : G →* Matrix.GeneralLinearGroup (Fin 2) R)
    (hirr : IsIrreducibleRep (matGLToLinRep ((mapGLHom (algebraMap R K)).comp ρ_int)))
    (χ₁ χ₂ : G →* (R ⧸ Ideal.span {ϖ})ˣ)
    (Φ₀ : ((Fin 2 → R) ⧸ (ϖ • (⊤ : Submodule R (Fin 2 → R)))) ≃ₗ[R]
      ((R ⧸ Ideal.span {ϖ}) × (R ⧸ Ideal.span {ϖ})))
    (hΦ₀ : ∀ g : G, ∀ q, Φ₀ (modUniformizerRep ϖ (matGLToLinRep ρ_int) g q) =
      ((χ₁ g : R ⧸ Ideal.span {ϖ}) * (Φ₀ q).1, (χ₂ g : R ⧸ Ideal.span {ϖ}) * (Φ₀ q).2)) :
    let k := R ⧸ Ideal.span {ϖ}
    let ρ := matGLToLinRep ρ_int
    (∃ (L' : Submodule R (Fin 2 → R)) (m : ℕ) (hL' : IsGStable ρ L'),
      (ϖ ^ m) • (⊤ : Submodule R (Fin 2 → R)) ≤ L' ∧
        Nonempty (Module.Basis (Fin 2) R L') ∧
        ∃ c : CharExtCocycle k G χ₂ χ₁, charExtOneClass c ≠ 0 ∧
          ∃ Ψ : (L' ⧸ (ϖ • (⊤ : Submodule R L'))) ≃ₗ[R] (k × k),
            ∀ g : G, ∀ q, Ψ (modUniformizerRep ϖ (subrepOfStable ρ L' hL') g q) =
              blockExtRep (charToExtCocycle χ₂ χ₁ c) g (Ψ q)) ∧
      (∃ (L'' : Submodule R (Fin 2 → R)) (m : ℕ) (hL'' : IsGStable ρ L''),
        (ϖ ^ m) • (⊤ : Submodule R (Fin 2 → R)) ≤ L'' ∧
          Nonempty (Module.Basis (Fin 2) R L'') ∧
          ∃ c : CharExtCocycle k G χ₁ χ₂, charExtOneClass c ≠ 0 ∧
            ∃ Ψ : (L'' ⧸ (ϖ • (⊤ : Submodule R L''))) ≃ₗ[R] (k × k),
              ∀ g : G, ∀ q, Ψ (modUniformizerRep ϖ (subrepOfStable ρ L'' hL'') g q) =
                blockExtRep (charToExtCocycle χ₁ χ₂ c) g (Ψ q)) := by
  refine ⟨ribet_single_char_branch hϖ ρ_int hirr χ₁ χ₂ Φ₀ hΦ₀, ?_⟩
  let k := R ⧸ Ideal.span {ϖ}
  exact ribet_single_char_branch hϖ ρ_int hirr χ₂ χ₁ (Φ₀.trans (LinearEquiv.prodComm R k k))
    (fun g q ↦ by simp [hΦ₀ g q])

end RibetLattice

end ModularityLifting.RibetLattice.ResidualExtension
