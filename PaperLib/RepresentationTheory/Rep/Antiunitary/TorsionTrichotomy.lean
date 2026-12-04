module

public import PaperLib.RepresentationTheory.Rep.Antiunitary.HermitianSchur

/-!
# Wigner Torsion Trichotomy (`R ∈ {1, 2, 4}`) and Concrete Realizations

This module proves that the real commutant `PaperLib.Antiunitary.corepCommutant` of an irreducible
unitary projective corepresentation is a finite-dimensional real division ring (Frobenius--Wigner
theorem) of real dimension in `{1, 2, 4}`, establishes the Wigner torsion trichotomy
`torsionNumber H M = 1 ∨ torsionNumber H M = 2 ∨ torsionNumber H M = 4`, and constructs explicit
non-degenerate realizations of all three torsion classes ($R = 1, 2, 4$). All results are proved
under standard Lean axioms.

## Main declarations

* `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.conjTranspose_mul_self_eq_smul_one`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.isUnit_of_mem_corepCommutant_of_ne_zero`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.divisionRingCorepCommutant`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.finrank_corepCommutant_mem`,
  `PaperLib.Antiunitary.IsUnitaryProjectiveCorep.torsionNumber_eq_one_or_two_or_four`.
* `PaperLib.Antiunitary.realTypeMatrix`, `PaperLib.Antiunitary.realTypeCorep`,
  `PaperLib.Antiunitary.complexTypeSubgroup`,
  `PaperLib.Antiunitary.instFintypeComplexTypeSubgroup`,
  `PaperLib.Antiunitary.complexTypeSubgroup_index`,
  `PaperLib.Antiunitary.complexTypeMatrix`, `PaperLib.Antiunitary.complexTypeCorep`,
  `PaperLib.Antiunitary.quaternionicTypeMatrix`, `PaperLib.Antiunitary.quaternionicTypeCorep`.
-/

public section

open scoped Matrix InnerProductSpace

namespace PaperLib.Antiunitary

section TorsionTrichotomy

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

namespace IsUnitaryProjectiveCorep

variable {H : Subgroup G} {M : G → Matrix ι ι ℂ} {ω : G → G → Circle}

/-- **Norm-square scalar identity in an irreducible `corepCommutant`**: for every
`X ∈ corepCommutant H M`, there exists `b ≥ 0` such that `Xᴴ * X = (b : ℂ) • 1`,
`X * Xᴴ = (b : ℂ) • 1`, and `b = 0 ↔ X = 0`. -/
theorem conjTranspose_mul_self_eq_smul_one (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : IsIrreducibleCorep H M) {X : Matrix ι ι ℂ} (hX : X ∈ corepCommutant H M) :
    ∃ b : ℝ, 0 ≤ b ∧ Xᴴ * X = (b : ℂ) • 1 ∧ X * Xᴴ = (b : ℂ) • 1 ∧ (b = 0 ↔ X = 0) := by
  have := hirr.nonempty
  have hschur := (hM.isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one).mp hirr
  have hXH : Xᴴ ∈ corepCommutant H M := hM.conjTranspose_mem_corepCommutant hX
  obtain ⟨b, hb⟩ := hschur (Xᴴ * X)
    ((mem_hermitianCorepCommutant_iff H M _).mpr
      ⟨Matrix.isHermitian_conjTranspose_mul_self X, (corepCommutant H M).mul_mem hXH hX⟩)
  obtain ⟨b', hb'⟩ := hschur (X * Xᴴ)
    ((mem_hermitianCorepCommutant_iff H M _).mpr
      ⟨Matrix.isHermitian_mul_conjTranspose_self X, (corepCommutant H M).mul_mem hX hXH⟩)
  have hcard_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have htr_eq : (Xᴴ * X).trace = (b : ℂ) * (Fintype.card ι : ℂ) := by
    rw [hb, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  have htr_re : ((Xᴴ * X).trace).re = ∑ i : ι, ∑ j : ι, ‖X j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      neg_mul, sub_neg_eq_add]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  have hb_re : ((Xᴴ * X).trace).re = b * (Fintype.card ι : ℝ) := by rw [htr_eq]; norm_cast
  have hsum_nonneg : 0 ≤ ∑ i : ι, ∑ j : ι, ‖X j i‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hb_nonneg : 0 ≤ b := by nlinarith [hb_re.symm.trans htr_re]
  have hbb' : b' = b := by
    have hcomm_tr : (b' : ℂ) * (Fintype.card ι : ℂ) = (b : ℂ) * (Fintype.card ι : ℂ) := by
      calc (b' : ℂ) * (Fintype.card ι : ℂ) = (X * Xᴴ).trace := by
            rw [hb', Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
        _ = (b : ℂ) * (Fintype.card ι : ℂ) := by rw [Matrix.trace_mul_comm, htr_eq]
    have hre := congrArg Complex.re hcomm_tr
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    nlinarith
  rw [hbb'] at hb'
  refine ⟨b, hb_nonneg, hb, hb', ⟨fun hb0 ↦ ?_, fun hX0 ↦ ?_⟩⟩
  · have hsum0 : ∑ i : ι, ∑ j : ι, ‖X j i‖ ^ 2 = 0 := by rw [← htr_re, hb_re, hb0, zero_mul]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0
    ext j i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg
      fun _ _ ↦ sq_nonneg _).mp (hi0 i (Finset.mem_univ i)) j (Finset.mem_univ j)))
  · subst hX0; simp only [Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.trace_zero,
      Complex.zero_re] at hb_re
    nlinarith

/-- Every nonzero element `X ∈ corepCommutant H M` of an irreducible corepresentation is a unit in
`Matrix ι ι ℂ`. -/
theorem isUnit_of_mem_corepCommutant_of_ne_zero (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : IsIrreducibleCorep H M) {X : Matrix ι ι ℂ} (hX : X ∈ corepCommutant H M)
    (hne : X ≠ 0) : IsUnit X := by
  obtain ⟨b, _, hbL, hbR, hb0⟩ := hM.conjTranspose_mul_self_eq_smul_one hirr hX
  have hb_ne : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt hb0.mp hne)
  exact ⟨⟨X, (b : ℂ)⁻¹ • Xᴴ,
    by rw [Matrix.mul_smul, hbR, smul_smul, inv_mul_cancel₀ hb_ne, one_smul],
    by rw [Matrix.smul_mul, hbL, smul_smul, inv_mul_cancel₀ hb_ne, one_smul]⟩, rfl⟩

/-- **Corepresentation Schur's lemma (`DivisionRing` structure)**: the real commutant
`corepCommutant H M` of an irreducible unitary projective corepresentation is a division ring. -/
@[instance_reducible]
noncomputable def divisionRingCorepCommutant (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : IsIrreducibleCorep H M) : DivisionRing (corepCommutant H M) := by
  classical
  have hne := hirr.nonempty
  have hnt : Nontrivial (corepCommutant H M) := ⟨⟨0, 1, fun h01 ↦ by
    have h := congrFun (congrFun (congrArg Subtype.val h01) (Classical.arbitrary ι))
      (Classical.arbitrary ι)
    simp at h⟩⟩
  refine DivisionRing.ofIsUnitOrEqZero fun x ↦ ?_
  by_cases hx : x = 0
  · exact Or.inr hx
  · obtain ⟨b, _, hbL, hbR, hb0⟩ := hM.conjTranspose_mul_self_eq_smul_one hirr x.2
    have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mt hb0.mp fun h0 ↦ hx (Subtype.ext h0))
    let y : corepCommutant H M :=
      ⟨b⁻¹ • x.1ᴴ, (corepCommutant H M).smul_mem (hM.conjTranspose_mem_corepCommutant x.2) b⁻¹⟩
    refine Or.inl ⟨⟨x, y, Subtype.ext ?_, Subtype.ext ?_⟩, rfl⟩
    · change x.1 * (b⁻¹ • x.1ᴴ) = 1
      rw [← Complex.coe_smul, Matrix.mul_smul, hbR, smul_smul]; push_cast
      rw [inv_mul_cancel₀ hbC, one_smul]
    · change (b⁻¹ • x.1ᴴ) * x.1 = 1
      rw [← Complex.coe_smul, Matrix.smul_mul, hbL, smul_smul]; push_cast
      rw [inv_mul_cancel₀ hbC, one_smul]

/-- **Frobenius--Wigner commutant dimension trichotomy**: for any irreducible unitary projective
corepresentation `(H, M)`, `Module.finrank ℝ (corepCommutant H M) ∈ ({1, 2, 4} : Set ℕ)`. -/
theorem finrank_corepCommutant_mem (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : IsIrreducibleCorep H M) :
    Module.finrank ℝ (corepCommutant H M) ∈ ({1, 2, 4} : Set ℕ) := by
  have := hirr.nonempty; obtain ⟨i₀⟩ := ‹Nonempty ι›
  let D₀ := skewHermitianCorepCommutant H M
  let splitEquiv : (hermitianCorepCommutant H M × D₀) ≃ₗ[ℝ] (corepCommutant H M) :=
    { toFun p := ⟨p.1.1 + p.2.1, (corepCommutant H M).add_mem
        ((mem_hermitianCorepCommutant_iff H M _).mp p.1.2).2
        ((mem_skewHermitianCorepCommutant_iff H M _).mp p.2.2).2⟩
      invFun x :=
        (⟨(2 : ℝ)⁻¹ • (x.1 + x.1ᴴ), (mem_hermitianCorepCommutant_iff H M _).mpr
            ⟨by rw [← Complex.coe_smul, Matrix.IsHermitian, Matrix.conjTranspose_smul,
                  Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]; simp,
             (corepCommutant H M).smul_mem
               ((corepCommutant H M).add_mem x.2 (hM.conjTranspose_mem_corepCommutant x.2)) _⟩⟩,
         ⟨(2 : ℝ)⁻¹ • (x.1 - x.1ᴴ), (mem_skewHermitianCorepCommutant_iff H M _).mpr
            ⟨by rw [← Complex.coe_smul, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
                  Matrix.conjTranspose_conjTranspose, ← neg_sub x.1 x.1ᴴ, smul_neg]; simp,
             (corepCommutant H M).smul_mem
               ((corepCommutant H M).sub_mem x.2 (hM.conjTranspose_mem_corepCommutant x.2)) _⟩⟩)
      left_inv := fun ⟨a, b⟩ ↦ by
        have ha := (mem_hermitianCorepCommutant_iff H M _).mp a.2
        have hb := (mem_skewHermitianCorepCommutant_iff H M _).mp b.2
        apply Prod.ext <;> apply Subtype.ext <;> change (2 : ℝ)⁻¹ • _ = _
        · rw [Matrix.conjTranspose_add, ha.1.eq, hb.1,
            show (a.1 + b.1) + (a.1 + -b.1) = (2 : ℝ) • a.1 by rw [two_smul]; abel,
            smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
        · rw [Matrix.conjTranspose_add, ha.1.eq, hb.1,
            show (a.1 + b.1) - (a.1 + -b.1) = (2 : ℝ) • b.1 by rw [two_smul]; abel,
            smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      right_inv x := Subtype.ext <| by
        change (2 : ℝ)⁻¹ • (x.1 + x.1ᴴ) + (2 : ℝ)⁻¹ • (x.1 - x.1ᴴ) = x.1
        rw [← smul_add, show (x.1 + x.1ᴴ) + (x.1 - x.1ᴴ) = (2 : ℝ) • x.1 by rw [two_smul]; abel,
          smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
      map_add' p q := Subtype.ext <| by
        change (p.1.1 + q.1.1) + (p.2.1 + q.2.1) = (p.1.1 + p.2.1) + (q.1.1 + q.2.1); abel
      map_smul' r p := Subtype.ext <| by
        change r • p.1.1 + r • p.2.1 = r • (p.1.1 + p.2.1); rw [smul_add] }
  have hdim_split : Module.finrank ℝ (corepCommutant H M) = 1 + Module.finrank ℝ D₀ := by
    rw [← splitEquiv.finrank_eq, Module.finrank_prod,
      (hM.isIrreducibleCorep_iff_finrank_hermitianCorepCommutant_eq_one).mp hirr]
  let d : ℝ := Fintype.card ι
  have hd_ne : d ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos : 0 < d).ne'
  let B : D₀ → D₀ → ℝ := fun x y ↦ -d⁻¹ * ((x.1 * y.1).trace).re
  have hschur := (hM.isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one).mp hirr
  have hcliff : ∀ x y : D₀, x.1 * y.1 + y.1 * x.1 = ((-2 * B x y : ℝ) : ℂ) • 1 := fun x y ↦ by
    have hx := (mem_skewHermitianCorepCommutant_iff H M _).mp x.2
    have hy := (mem_skewHermitianCorepCommutant_iff H M _).mp y.2
    have hH_mem : -(x.1 * y.1 + y.1 * x.1) ∈ hermitianCorepCommutant H M :=
      (mem_hermitianCorepCommutant_iff H M _).mpr
        ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, Matrix.conjTranspose_add,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hx.1, hy.1]; simp [add_comm],
         (corepCommutant H M).neg_mem ((corepCommutant H M).add_mem
           ((corepCommutant H M).mul_mem hx.2 hy.2) ((corepCommutant H M).mul_mem hy.2 hx.2))⟩
    obtain ⟨c, hc⟩ := hschur _ hH_mem
    have hxy : x.1 * y.1 + y.1 * x.1 = ((-c : ℝ) : ℂ) • 1 := by
      simpa [← Complex.ofReal_neg] using congrArg Neg.neg hc
    have htr := congrArg (fun Z : Matrix ι ι ℂ ↦ Z.trace.re) hxy
    rw [Matrix.trace_add, Matrix.trace_mul_comm y.1 x.1, Matrix.trace_smul, Matrix.trace_one,
      smul_eq_mul, Complex.add_re, show (((-c : ℝ) : ℂ) * (Fintype.card ι : ℂ)).re = -c * d by
        dsimp only [d]; rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]]
      at htr
    rwa [show -c = -2 * B x y by
      dsimp only [B]
      calc -c = (-c * d) * d⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hd_ne, mul_one]
        _ = (((x.1 * y.1).trace).re + ((x.1 * y.1).trace).re) * d⁻¹ := by rw [← htr]
        _ = -2 * (-d⁻¹ * ((x.1 * y.1).trace).re) := by ring] at hxy
  have hB_symm : ∀ x y : D₀, B x y = B y x := fun x y ↦ by
    dsimp only [B]; rw [Matrix.trace_mul_comm]
  have hB_add : ∀ x y z : D₀, B x (y + z) = B x y + B x z := fun x y z ↦ by
    dsimp only [B]; change -d⁻¹ * ((x.1 * (y.1 + z.1)).trace).re = _
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re]; ring
  have hB_smul : ∀ (r : ℝ) (x y : D₀), B x (r • y) = r * B x y := fun r x y ↦ by
    dsimp only [B]; change -d⁻¹ * ((x.1 * (r • y.1)).trace).re = _
    rw [← Complex.coe_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]; ring
  have hB_sub : ∀ x y z : D₀, B x (y - z) = B x y - B x z := fun x y z ↦ by
    rw [sub_eq_add_neg, ← neg_one_smul ℝ z, hB_add, hB_smul]; ring
  have hB_lsmul : ∀ (r : ℝ) (x y : D₀), B (r • x) y = r * B x y := fun r x y ↦ by
    rw [hB_symm, hB_smul, hB_symm]
  have hsq_B : ∀ x : D₀, x.1 * x.1 = ((-B x x : ℝ) : ℂ) • 1 := fun x ↦ by
    have h1 : (2 : ℂ) • (x.1 * x.1) = (2 : ℂ) • (((-B x x : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) := by
      rw [two_smul, hcliff x x, smul_smul]; congr 1; push_cast; ring
    exact (smul_right_injective (Matrix ι ι ℂ) (two_ne_zero : (2 : ℂ) ≠ 0)) h1
  have hB_pos : ∀ {x : D₀}, x ≠ 0 → 0 < B x x := fun {x} hx ↦ by
    have hx_mem := (mem_skewHermitianCorepCommutant_iff H M _).mp x.2
    obtain ⟨b, hb_nonneg, hbL, _, hb0⟩ := hM.conjTranspose_mul_self_eq_smul_one hirr hx_mem.2
    have hb_pos : 0 < b :=
      lt_of_le_of_ne hb_nonneg (Ne.symm (mt hb0.mp fun h0 ↦ hx (Subtype.ext h0)))
    have heq : ((-B x x : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = (-b : ℂ) • 1 := by
      rw [← hsq_B x]; have h1 := hbL; rw [hx_mem.1, Matrix.neg_mul] at h1
      simpa using congrArg Neg.neg h1
    have hentry := congrFun (congrFun heq i₀) i₀
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      ← Complex.ofReal_neg, Complex.ofReal_inj] at hentry
    linarith
  have entry_eq : ∀ {c₁ c₂ : ℂ}, c₁ • (1 : Matrix ι ι ℂ) = c₂ • 1 → c₁ = c₂ := fun h ↦ by
    simpa using congrFun (congrFun h i₀) i₀
  let n := Module.finrank ℝ D₀
  rcases Nat.lt_or_ge n 2 with hn2 | hn2
  · rcases (by omega : n = 0 ∨ n = 1) with h0 | h1
    · simp [hdim_split, show Module.finrank ℝ D₀ = 0 from h0]
    · simp [hdim_split, show Module.finrank ℝ D₀ = 1 from h1]
  · suffices h3 : Module.finrank ℝ D₀ = 3 by simp [hdim_split, h3]
    let b₀ : Module.Basis (Fin n) ℝ D₀ := Module.finBasis ℝ D₀
    have hB_unit : ∀ {z : D₀}, 0 < B z z →
        B ((Real.sqrt (B z z))⁻¹ • z) ((Real.sqrt (B z z))⁻¹ • z) = 1 := fun {z} hz ↦ by
      have hs := Real.sqrt_ne_zero'.mpr hz
      rw [hB_lsmul, hB_smul]; field_simp; exact (Real.sq_sqrt hz.le).symm
    let u₁ : D₀ := b₀ ⟨0, by omega⟩
    let J₁ : D₀ := (Real.sqrt (B u₁ u₁))⁻¹ • u₁
    have hBJ₁ : B J₁ J₁ = 1 := hB_unit (hB_pos (b₀.ne_zero _))
    have hJ₁_sq : J₁.1 * J₁.1 = -1 := by simpa [hBJ₁] using hsq_B J₁
    let u₂ : D₀ := b₀ ⟨1, by omega⟩
    let v₂ : D₀ := u₂ - B J₁ u₂ • J₁
    have hv₂_ne : v₂ ≠ 0 := fun h0 ↦ by
      have hu₂ : u₂ = (B J₁ u₂ * (Real.sqrt (B u₁ u₁))⁻¹) • u₁ := by
        simpa [v₂, J₁, smul_smul, sub_eq_zero] using h0
      have hcoord := congrArg (fun z ↦ b₀.repr z ⟨1, by omega⟩) hu₂
      simp [u₁, u₂] at hcoord
    let J₂ : D₀ := (Real.sqrt (B v₂ v₂))⁻¹ • v₂
    have hBJ₂ : B J₂ J₂ = 1 := hB_unit (hB_pos hv₂_ne)
    have hJ₂_sq : J₂.1 * J₂.1 = -1 := by simpa [hBJ₂] using hsq_B J₂
    have hB12 : B J₁ J₂ = 0 := by
      have hv12 : B J₁ v₂ = 0 := by
        dsimp only [v₂]; rw [hB_sub, hB_smul, hBJ₁, mul_one, sub_self]
      dsimp only [J₂]; rw [hB_smul, hv12, mul_zero]
    have hanti12 : J₂.1 * J₁.1 = -(J₁.1 * J₂.1) := eq_neg_of_add_eq_zero_right <| by
      have h := hcliff J₁ J₂; rw [hB12, mul_zero, Complex.ofReal_zero, zero_smul] at h; exact h
    have hJ₁ := (mem_skewHermitianCorepCommutant_iff H M _).mp J₁.2
    have hJ₂ := (mem_skewHermitianCorepCommutant_iff H M _).mp J₂.2
    let J₃ : D₀ := ⟨J₁.1 * J₂.1, (mem_skewHermitianCorepCommutant_iff H M _).mpr
      ⟨by rw [Matrix.conjTranspose_mul, hJ₂.1, hJ₁.1, Matrix.neg_mul, Matrix.mul_neg,
            neg_neg, hanti12], (corepCommutant H M).mul_mem hJ₁.2 hJ₂.2⟩⟩
    have hJ₃_sq : J₃.1 * J₃.1 = -1 := by
      change (J₁.1 * J₂.1) * (J₁.1 * J₂.1) = -1
      calc (J₁.1 * J₂.1) * (J₁.1 * J₂.1) = J₁.1 * (J₂.1 * J₁.1) * J₂.1 := by
            simp only [Matrix.mul_assoc]
        _ = -(J₁.1 * (J₁.1 * J₂.1)) * J₂.1 := by rw [hanti12, Matrix.mul_neg, Matrix.neg_mul]
        _ = -((J₁.1 * J₁.1) * (J₂.1 * J₂.1)) := by simp only [Matrix.neg_mul, Matrix.mul_assoc]
        _ = -1 := by rw [hJ₁_sq, hJ₂_sq]; simp
    have hBJ₃ : B J₃ J₃ = 1 := by
      have heq : ((-B J₃ J₃ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) = (-1 : ℂ) • 1 := by
        rw [← hsq_B J₃, hJ₃_sq, neg_one_smul]
      exact neg_inj.mp (Complex.ofReal_inj.mp (by simpa using entry_eq heq))
    have orth_of_anti : ∀ {x y : D₀}, x.1 * y.1 + y.1 * x.1 = 0 → B x y = 0 := fun {x y} hsum ↦ by
      have h2 : (-2 * B x y : ℝ) = 0 :=
        Complex.ofReal_eq_zero.mp (entry_eq ((hcliff x y).symm.trans (by rw [hsum, zero_smul])))
      linarith
    have hB13 : B J₁ J₃ = 0 := orth_of_anti <| by
      change J₁.1 * (J₁.1 * J₂.1) + (J₁.1 * J₂.1) * J₁.1 = 0
      rw [← Matrix.mul_assoc, hJ₁_sq, Matrix.neg_mul, Matrix.one_mul,
        Matrix.mul_assoc J₁.1 J₂.1 J₁.1, hanti12, Matrix.mul_neg, ← Matrix.mul_assoc,
        hJ₁_sq, Matrix.neg_mul, Matrix.one_mul, neg_neg, neg_add_cancel]
    have hB23 : B J₂ J₃ = 0 := orth_of_anti <| by
      change J₂.1 * (J₁.1 * J₂.1) + (J₁.1 * J₂.1) * J₂.1 = 0
      rw [← Matrix.mul_assoc J₂.1 J₁.1 J₂.1, hanti12, Matrix.neg_mul]
      simp only [Matrix.mul_assoc, hJ₂_sq, Matrix.mul_neg, Matrix.mul_one, neg_neg, add_neg_cancel]
    have hB21 := (hB_symm J₂ J₁).trans hB12
    have hB31 := (hB_symm J₃ J₁).trans hB13
    have hB32 := (hB_symm J₃ J₂).trans hB23
    have anti_of_orth : ∀ {x y : D₀}, B x y = 0 → y.1 * x.1 = -(x.1 * y.1) := fun {x y} h0 ↦ by
      have h := hcliff x y; rw [h0, mul_zero, Complex.ofReal_zero, zero_smul] at h
      exact eq_neg_of_add_eq_zero_right h
    have hB_lin : ∀ (a b c : ℝ) (y : D₀),
        B y (a • J₁ + b • J₂ + c • J₃) = a * B y J₁ + b * B y J₂ + c * B y J₃ := fun a b c y ↦ by
      rw [hB_add, hB_add, hB_smul a y J₁, hB_smul b y J₂, hB_smul c y J₃]
    have hspan_all : ∀ y : D₀, y = B J₁ y • J₁ + B J₂ y • J₂ + B J₃ y • J₃ := fun y ↦ by
      let w : D₀ := y - (B J₁ y • J₁ + B J₂ y • J₂ + B J₃ y • J₃)
      have hw1 : B J₁ w = 0 := by dsimp only [w]; rw [hB_sub, hB_lin, hBJ₁, hB12, hB13]; ring
      have hw2 : B J₂ w = 0 := by dsimp only [w]; rw [hB_sub, hB_lin, hB21, hBJ₂, hB23]; ring
      have hw3 : B J₃ w = 0 := by dsimp only [w]; rw [hB_sub, hB_lin, hB31, hB32, hBJ₃]; ring
      have ha1 := anti_of_orth hw1; have ha2 := anti_of_orth hw2; have ha3 := anti_of_orth hw3
      have hcomm3 : w.1 * J₃.1 = J₃.1 * w.1 := by
        change w.1 * (J₁.1 * J₂.1) = (J₁.1 * J₂.1) * w.1
        calc w.1 * (J₁.1 * J₂.1) = (w.1 * J₁.1) * J₂.1 := (Matrix.mul_assoc _ _ _).symm
          _ = -(J₁.1 * (w.1 * J₂.1)) := by rw [ha1, Matrix.neg_mul, Matrix.mul_assoc]
          _ = (J₁.1 * J₂.1) * w.1 := by rw [ha2, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      have hJ3w : J₃.1 * w.1 = 0 := by
        have h2 : (2 : ℂ) • (J₃.1 * w.1) = (2 : ℂ) • 0 := by
          rw [smul_zero, two_smul]
          calc J₃.1 * w.1 + J₃.1 * w.1 = w.1 * J₃.1 + J₃.1 * w.1 := by rw [hcomm3]
            _ = 0 := by rw [ha3, neg_add_cancel]
        exact (smul_right_injective (Matrix ι ι ℂ) (two_ne_zero : (2 : ℂ) ≠ 0)) h2
      exact sub_eq_zero.mp (Subtype.ext <| by
        calc w.1 = -((-1 : Matrix ι ι ℂ) * w.1) := by simp
          _ = -(J₃.1 * (J₃.1 * w.1)) := by rw [← hJ₃_sq, Matrix.mul_assoc]
          _ = 0 := by rw [hJ3w, Matrix.mul_zero, neg_zero])
    let quatEquiv : D₀ ≃ₗ[ℝ] (Fin 3 → ℝ) :=
      { toFun y := ![B J₁ y, B J₂ y, B J₃ y]
        invFun c := c 0 • J₁ + c 1 • J₂ + c 2 • J₃
        left_inv y := (hspan_all y).symm
        right_inv c := by
          ext k; fin_cases k
          · simp [hB_add, hB_smul, hBJ₁, hB12, hB13]
          · simp [hB_add, hB_smul, hB21, hBJ₂, hB23]
          · simp [hB_add, hB_smul, hB31, hB32, hBJ₃]
        map_add' x y := by ext k; fin_cases k <;> simp [hB_add]
        map_smul' r x := by ext k; fin_cases k <;> simp [hB_smul] }
    simpa using quatEquiv.finrank_eq

/-- **Wigner torsion trichotomy**: for any irreducible unitary projective corepresentation `(H, M)`
with finite unitary subgroup `H`,
`torsionNumber H M = 1 ∨ torsionNumber H M = 2 ∨ torsionNumber H M = 4`. -/
theorem torsionNumber_eq_one_or_two_or_four [Fintype H] (hM : IsUnitaryProjectiveCorep H M ω)
    (hirr : IsIrreducibleCorep H M) :
    torsionNumber H M = 1 ∨ torsionNumber H M = 2 ∨ torsionNumber H M = 4 := by
  rw [hM.torsionNumber_eq_finrank_unitaryCommutant,
    ← hM.finrank_corepCommutant_eq_finrank_unitaryCommutant]
  rcases hM.finrank_corepCommutant_mem hirr with h1 | h2 | h4
  · left; simp [h1]
  · right; left; simp [h2]
  · right; right; rw [h4]; norm_num

end IsUnitaryProjectiveCorep

end TorsionTrichotomy

/-! ### Section 4: Concrete Witnesses for Wigner Torsion Numbers `R = 1, 2, 4` -/

section CorepWitnesses

/-! #### 4.1 Real-Type (`R = 1`) Witness on `Multiplicative (ZMod 2)` with `H = ⊥` -/

/-- Trivial `1`-dimensional corepresentation matrix map on `Multiplicative (ZMod 2)`. -/
def realTypeMatrix (_g : Multiplicative (ZMod 2)) : Matrix (Fin 1) (Fin 1) ℂ := 1

/-- Definitional expansion of `PaperLib.Antiunitary.realTypeMatrix`. -/
theorem realTypeMatrix_def :
    realTypeMatrix = fun _g : Multiplicative (ZMod 2) ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) := (rfl)

/-- Evaluation of `PaperLib.Antiunitary.realTypeMatrix`. -/
@[grind =]
theorem realTypeMatrix_apply (g : Multiplicative (ZMod 2)) : realTypeMatrix g = 1 := (rfl)

/-- Concrete **real-type (`R = 1`) irreducible corepresentation witness** on
`(Multiplicative (ZMod 2), ⊥)` with `M g = 1` and `ω = 1`. -/
theorem realTypeCorep :
    IsUnitaryProjectiveCorep (⊥ : Subgroup (Multiplicative (ZMod 2))) realTypeMatrix
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle) ∧
      IsIrreducibleCorep (⊥ : Subgroup (Multiplicative (ZMod 2))) realTypeMatrix ∧
      torsionNumber (⊥ : Subgroup (Multiplicative (ZMod 2))) realTypeMatrix = 1 := by
  have hM : IsUnitaryProjectiveCorep (⊥ : Subgroup (Multiplicative (ZMod 2))) realTypeMatrix
      (1 : Multiplicative (ZMod 2) → Multiplicative (ZMod 2) → Circle) :=
    (isUnitaryProjectiveCorep_iff _ _ _).mpr
      ⟨zmodTwoBot_index, inferInstance, fun _ ↦ OneMemClass.one_mem _,
        rfl, fun _ _ ↦ by simp [realTypeMatrix_apply]⟩
  refine ⟨hM, (isIrreducibleCorep_iff _ _).mpr ⟨inferInstance, fun W _ ↦ ?_⟩,
    by simp [torsionNumber_def, realTypeMatrix_apply]⟩
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    have hv0 : v.ofLp 0 ≠ 0 := fun h0 ↦ hv_ne (PiLp.ext fun i ↦ by fin_cases i; exact h0)
    refine Or.inr (eq_top_iff.mpr fun w _ ↦ ?_)
    rw [show w = (w.ofLp 0 / v.ofLp 0) • v from
      PiLp.ext fun i ↦ by fin_cases i; simp [div_mul_cancel₀ _ hv0]]
    exact W.smul_mem _ hv_mem

/-! #### 4.2 Complex-Type (`R = 2`) Witness on `ZMod 4 × ZMod 2` -/

/-- Unitary index-`2` subgroup `⊤ × {1}` of
`Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`. -/
def complexTypeSubgroup : Subgroup (Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :=
  (⊤ : Subgroup (Multiplicative (ZMod 4))).prod (⊥ : Subgroup (Multiplicative (ZMod 2)))

/-- Definitional expansion of `PaperLib.Antiunitary.complexTypeSubgroup`. -/
theorem complexTypeSubgroup_def :
    complexTypeSubgroup =
      (⊤ : Subgroup (Multiplicative (ZMod 4))).prod (⊥ : Subgroup (Multiplicative (ZMod 2))) :=
  (rfl)

/-- Membership characterization for `PaperLib.Antiunitary.complexTypeSubgroup`. -/
@[simp, grind =]
theorem mem_complexTypeSubgroup_iff
    (g : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :
    g ∈ complexTypeSubgroup ↔ g.2 = 1 := by simp [complexTypeSubgroup_def, Subgroup.mem_prod]

/-- `Fintype` instance on `PaperLib.Antiunitary.complexTypeSubgroup`. -/
instance instFintypeComplexTypeSubgroup : Fintype complexTypeSubgroup :=
  Fintype.ofEquiv (Multiplicative (ZMod 4))
    { toFun a := ⟨(a, 1), by simp⟩
      invFun h := h.1.1
      left_inv _ := rfl
      right_inv h := Subtype.ext (Prod.ext rfl ((mem_complexTypeSubgroup_iff h.1).mp h.2).symm) }

/-- `complexTypeSubgroup` has index `2`. -/
theorem complexTypeSubgroup_index : complexTypeSubgroup.index = 2 := by
  rw [complexTypeSubgroup_def, Subgroup.index_prod, Subgroup.index_top, zmodTwoBot_index, one_mul]

/-- `2 × 2` corepresentation matrix map on `Multiplicative (ZMod 4) × Multiplicative (ZMod 2)`
realizing Wigner torsion `R = 2`. -/
noncomputable def complexTypeMatrix
    (g : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  let D : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.diagonal ![Complex.I ^ g.1.toAdd.val, (-Complex.I) ^ g.1.toAdd.val]
  let σ_x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  if g.2 = 1 then D else D * σ_x

/-- Definitional expansion of `PaperLib.Antiunitary.complexTypeMatrix`. -/
theorem complexTypeMatrix_def
    (g : Multiplicative (ZMod 4) × Multiplicative (ZMod 2)) :
    complexTypeMatrix g =
      (if g.2 = 1 then
        Matrix.diagonal ![Complex.I ^ g.1.toAdd.val, (-Complex.I) ^ g.1.toAdd.val]
      else
        Matrix.diagonal ![Complex.I ^ g.1.toAdd.val, (-Complex.I) ^ g.1.toAdd.val] *
          Matrix.of ![![0, 1], ![1, 0]]) := (rfl)

private lemma pow_four_zmod (z : ℂ) (hz : z ^ 4 = 1) (a b : ZMod 4) :
    z ^ (a + b).val = z ^ a.val * z ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  conv_rhs =>
    rw [(Nat.div_add_mod (a.val + b.val) 4).symm, pow_add, pow_mul, hz, one_pow, one_mul]

private lemma star_complex_I_pow (n : ℕ) : star (Complex.I ^ n) = (-Complex.I) ^ n := by
  rw [star_pow, Complex.star_def, Complex.conj_I]

private lemma star_neg_complex_I_pow (n : ℕ) : star ((-Complex.I) ^ n) = Complex.I ^ n := by
  rw [star_pow, Complex.star_def, map_neg, Complex.conj_I, neg_neg]

/-- Concrete **complex-type (`R = 2`) irreducible corepresentation witness** on
`(Multiplicative (ZMod 4) × Multiplicative (ZMod 2), complexTypeSubgroup)` with `ω = 1`. -/
theorem complexTypeCorep :
    IsUnitaryProjectiveCorep complexTypeSubgroup complexTypeMatrix
      (1 : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) →
        Multiplicative (ZMod 4) × Multiplicative (ZMod 2) → Circle) ∧
      IsIrreducibleCorep complexTypeSubgroup complexTypeMatrix ∧
      torsionNumber complexTypeSubgroup complexTypeMatrix = 2 := by
  classical
  let σ_x : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![0, 1], ![1, 0]]
  have hσ_sq : σ_x * σ_x = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ_x, Matrix.mul_apply]
  have hσ_conj : σ_xᴴ = σ_x := by ext i j; fin_cases i <;> fin_cases j <;> simp [σ_x]
  have hσ_swap : ∀ a b : ℂ,
      σ_x * Matrix.diagonal ![a, b] = Matrix.diagonal ![b, a] * σ_x := fun a b ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σ_x, Matrix.mul_apply]
  have hD_unit : ∀ n : ℕ,
      Matrix.diagonal ![Complex.I ^ n, (-Complex.I) ^ n] ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun n ↦ by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j; fin_cases i <;> fin_cases j <;> simp [← mul_pow]
  have hZ2_cases : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = Multiplicative.ofAdd 1 := by decide
  have hne1 : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hI4 : (Complex.I ^ 4 : ℂ) = 1 := by
    calc Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := by ring
      _ = 1 := by rw [Complex.I_sq]; norm_num
  have hnI4 : ((-Complex.I) ^ 4 : ℂ) = 1 := by rw [neg_pow, show (-1 : ℂ) ^ 4 = 1 by norm_num,
    one_mul, hI4]
  have hM : IsUnitaryProjectiveCorep complexTypeSubgroup complexTypeMatrix
      (1 : Multiplicative (ZMod 4) × Multiplicative (ZMod 2) →
        Multiplicative (ZMod 4) × Multiplicative (ZMod 2) → Circle) :=
    (isUnitaryProjectiveCorep_iff _ _ _).mpr
      ⟨complexTypeSubgroup_index, inferInstance,
      fun g ↦ by
        rcases hZ2_cases g.2 with hg2 | hg2
        · simp [complexTypeMatrix_def, hg2, hD_unit]
        · have h1 : complexTypeMatrix g =
              Matrix.diagonal ![Complex.I ^ g.1.toAdd.val, (-Complex.I) ^ g.1.toAdd.val] * σ_x :=
            by simp [complexTypeMatrix_def, hg2, hne1, σ_x]
          rw [h1, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
            Matrix.conjTranspose_mul, hσ_conj, Matrix.mul_assoc, ← Matrix.mul_assoc σ_x σ_x,
            hσ_sq, Matrix.one_mul, ← Matrix.star_eq_conjTranspose]
          exact Matrix.mem_unitaryGroup_iff.mp (hD_unit _),
      by ext i j; fin_cases i <;> fin_cases j <;> simp [complexTypeMatrix_def],
      fun g₁ g₂ ↦ by
        simp only [Pi.one_apply, Circle.coe_one, one_smul]
        have hD_mul : ∀ a b : ZMod 4,
            Matrix.diagonal ![Complex.I ^ a.val, (-Complex.I) ^ a.val] *
              Matrix.diagonal ![Complex.I ^ b.val, (-Complex.I) ^ b.val] =
            Matrix.diagonal ![Complex.I ^ (a + b).val, (-Complex.I) ^ (a + b).val] := fun a b ↦ by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j; fin_cases i <;> fin_cases j <;> simp [pow_four_zmod _ hI4, pow_four_zmod _ hnI4]
        have hD_star : ∀ b : ZMod 4,
            (Matrix.diagonal ![Complex.I ^ b.val, (-Complex.I) ^ b.val]).map star =
              Matrix.diagonal ![(-Complex.I) ^ b.val, Complex.I ^ b.val] := fun b ↦ by
          ext i j; fin_cases i <;> fin_cases j <;> simp
        rcases hZ2_cases g₁.2 with h1 | h1 <;> rcases hZ2_cases g₂.2 with h2 | h2
        · have hg₁ : g₁ ∈ complexTypeSubgroup := (mem_complexTypeSubgroup_iff g₁).mpr h1
          have hm2 : (g₁ * g₂).2 = 1 := by simp [h1, h2]
          simp [map_scalarAction_of_mem hg₁, complexTypeMatrix_def, h1, h2, hm2, hD_mul]
        · have hg₁ : g₁ ∈ complexTypeSubgroup := (mem_complexTypeSubgroup_iff g₁).mpr h1
          have hm2 : (g₁ * g₂).2 = Multiplicative.ofAdd 1 := by simp [h1, h2]
          simp [map_scalarAction_of_mem hg₁, complexTypeMatrix_def, h1, h2, hm2, hne1,
            ← Matrix.mul_assoc, hD_mul]
        · have hg₁ : g₁ ∉ complexTypeSubgroup := by simp [h1, hne1]
          have hm2 : (g₁ * g₂).2 = Multiplicative.ofAdd 1 := by simp [h1, h2]
          rw [map_scalarAction_of_notMem hg₁, complexTypeMatrix_def, complexTypeMatrix_def,
            complexTypeMatrix_def]
          simp only [h1, h2, hm2, hne1, ↓reduceIte, Prod.fst_mul, toAdd_mul, hD_star]
          rw [show (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) = σ_x from rfl,
            Matrix.mul_assoc, hσ_swap, ← Matrix.mul_assoc, hD_mul]
        · have hg₁ : g₁ ∉ complexTypeSubgroup := by simp [h1, hne1]
          have hm2 : (g₁ * g₂).2 = 1 := by simp [h1, h2, h11]
          have hmap : (Matrix.diagonal ![Complex.I ^ g₂.1.toAdd.val,
              (-Complex.I) ^ g₂.1.toAdd.val] * σ_x).map star =
              Matrix.diagonal ![(-Complex.I) ^ g₂.1.toAdd.val,
                Complex.I ^ g₂.1.toAdd.val] * σ_x := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [σ_x, Matrix.mul_apply]
          rw [map_scalarAction_of_notMem hg₁, complexTypeMatrix_def, complexTypeMatrix_def,
            complexTypeMatrix_def]
          simp only [h1, h2, hm2, hne1, ↓reduceIte, Prod.fst_mul, toAdd_mul]
          rw [show (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℂ) = σ_x from rfl, hmap]
          let D₁ := Matrix.diagonal ![Complex.I ^ g₁.1.toAdd.val, (-Complex.I) ^ g₁.1.toAdd.val]
          let D₂ := Matrix.diagonal ![Complex.I ^ g₂.1.toAdd.val, (-Complex.I) ^ g₂.1.toAdd.val]
          let D₂' :=
            Matrix.diagonal ![(-Complex.I) ^ g₂.1.toAdd.val, Complex.I ^ g₂.1.toAdd.val]
          change (D₁ * σ_x) * (D₂' * σ_x) = Matrix.diagonal
            ![Complex.I ^ (g₁.1.toAdd + g₂.1.toAdd).val,
              (-Complex.I) ^ (g₁.1.toAdd + g₂.1.toAdd).val]
          calc (D₁ * σ_x) * (D₂' * σ_x) = D₁ * (σ_x * D₂') * σ_x := by
                simp only [Matrix.mul_assoc]
            _ = (D₁ * D₂) * (σ_x * σ_x) := by
                rw [hσ_swap]; dsimp only [D₂]; simp only [Matrix.mul_assoc]
            _ = Matrix.diagonal ![Complex.I ^ (g₁.1.toAdd + g₂.1.toAdd).val,
                  (-Complex.I) ^ (g₁.1.toAdd + g₂.1.toAdd).val] := by
                rw [hσ_sq, Matrix.mul_one, hD_mul]⟩
  have hirr : IsIrreducibleCorep complexTypeSubgroup complexTypeMatrix := by
    rw [hM.isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one]
    intro Γ hΓ
    obtain ⟨hΓ_herm, hΓ_comm⟩ := (mem_hermitianCorepCommutant_iff _ _ _).mp hΓ
    have hgen : (Multiplicative.ofAdd (1 : ZMod 4), (1 : Multiplicative (ZMod 2))) ∈
        complexTypeSubgroup := by simp
    have hcomm1 := (mem_corepCommutant_iff _ _ _).mp hΓ_comm (Multiplicative.ofAdd 1, 1)
    rw [map_scalarAction_of_mem hgen] at hcomm1
    have hv1 : (1 : ZMod 4).val = 1 := rfl
    have hD1 : complexTypeMatrix (Multiplicative.ofAdd 1, 1) =
        Matrix.diagonal ![Complex.I, -Complex.I] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [complexTypeMatrix_def, hv1]
    rw [hD1] at hcomm1
    have h01 : Γ 0 1 = 0 := by
      have h := congrFun (congrFun hcomm1 0) 1
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      have hsub : (2 * Complex.I) * Γ 0 1 = 0 := by
        calc (2 * Complex.I) * Γ 0 1 = Complex.I * Γ 0 1 - Γ 0 1 * (-Complex.I) := by ring
          _ = 0 := sub_eq_zero.mpr h
      exact (mul_eq_zero.mp hsub).resolve_left (by norm_num [Complex.ext_iff])
    have h10 : Γ 1 0 = 0 := by
      have h := congrFun (congrFun hcomm1 1) 0
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.cons_val_zero,
        Matrix.cons_val_one] at h
      have hsub : (2 * Complex.I) * Γ 1 0 = 0 := by
        calc (2 * Complex.I) * Γ 1 0 = Γ 1 0 * Complex.I - (-Complex.I) * Γ 1 0 := by ring
          _ = 0 := sub_eq_zero.mpr h.symm
      exact (mul_eq_zero.mp hsub).resolve_left (by norm_num [Complex.ext_iff])
    have hT0_notMem : (1, Multiplicative.ofAdd (1 : ZMod 2)) ∉ complexTypeSubgroup := by
      simp [hne1]
    have hcommT := (mem_corepCommutant_iff _ _ _).mp hΓ_comm (1, Multiplicative.ofAdd 1)
    rw [map_scalarAction_of_notMem hT0_notMem] at hcommT
    have hDT : complexTypeMatrix (1, Multiplicative.ofAdd 1) = σ_x := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [complexTypeMatrix_def, hne1, σ_x]
    rw [hDT] at hcommT
    have hdiag_eq : star (Γ 1 1) = Γ 0 0 := by
      simpa [σ_x, Matrix.mul_apply] using congrFun (congrFun hcommT 0) 1
    have h00_real : star (Γ 0 0) = Γ 0 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΓ_herm.eq 0) 0
    have h11_eq : Γ 1 1 = Γ 0 0 := star_injective (hdiag_eq.trans h00_real.symm)
    have him : (Γ 0 0).im = 0 := by
      have h := congrArg Complex.im h00_real
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    have h00_C : Γ 0 0 = ((Γ 0 0).re : ℂ) := Complex.ext rfl (by simp [him])
    refine ⟨(Γ 0 0).re, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simpa using h00_C
    · simpa using h01
    · simpa using h10
    · simpa [h11_eq] using h00_C
  have htr : torsionNumber complexTypeSubgroup complexTypeMatrix = 2 := by
    let eH : complexTypeSubgroup ≃ Multiplicative (ZMod 4) :=
      { toFun h := h.1.1
        invFun a := ⟨(a, 1), by simp⟩
        left_inv h := Subtype.ext (Prod.ext rfl ((mem_complexTypeSubgroup_iff h.1).mp h.2).symm)
        right_inv _ := rfl }
    have hcardH : Fintype.card complexTypeSubgroup = 4 := by
      rw [Fintype.card_congr eH, Fintype.card_multiplicative, ZMod.card]
    have hsum : (∑ h : complexTypeSubgroup,
        (complexTypeMatrix h).trace * star (complexTypeMatrix h).trace) = 8 := by
      have huniv : (Finset.univ : Finset (Multiplicative (ZMod 4))) =
          {1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} := by decide
      rw [← Equiv.sum_comp eH.symm, huniv]
      have hdisj : (1 : Multiplicative (ZMod 4)) ∉
          ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} :
            Finset (Multiplicative (ZMod 4))) := by decide
      have hdisj1 : Multiplicative.ofAdd (1 : ZMod 4) ∉
          ({Multiplicative.ofAdd 2, Multiplicative.ofAdd 3} :
            Finset (Multiplicative (ZMod 4))) := by decide
      have hdisj2 : Multiplicative.ofAdd (2 : ZMod 4) ∉
          ({Multiplicative.ofAdd 3} : Finset (Multiplicative (ZMod 4))) := by decide
      rw [Finset.sum_insert hdisj, Finset.sum_insert hdisj1, Finset.sum_insert hdisj2,
        Finset.sum_singleton]
      have ht : ∀ a : Multiplicative (ZMod 4),
          (complexTypeMatrix (a, 1)).trace =
            Complex.I ^ a.toAdd.val + (-Complex.I) ^ a.toAdd.val := fun a ↦ by
        rw [complexTypeMatrix_def, (ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)),
          Matrix.trace_diagonal, Fin.sum_univ_two]; rfl
      change (complexTypeMatrix (1, 1)).trace * star (complexTypeMatrix (1, 1)).trace +
        ((complexTypeMatrix (Multiplicative.ofAdd 1, 1)).trace *
          star (complexTypeMatrix (Multiplicative.ofAdd 1, 1)).trace +
        ((complexTypeMatrix (Multiplicative.ofAdd 2, 1)).trace *
          star (complexTypeMatrix (Multiplicative.ofAdd 2, 1)).trace +
        (complexTypeMatrix (Multiplicative.ofAdd 3, 1)).trace *
          star (complexTypeMatrix (Multiplicative.ofAdd 3, 1)).trace)) = 8
      rw [ht 1, ht (Multiplicative.ofAdd 1), ht (Multiplicative.ofAdd 2),
        ht (Multiplicative.ofAdd 3)]
      have h0 : (1 : Multiplicative (ZMod 4)).toAdd.val = 0 := rfl
      have hv1' : (Multiplicative.ofAdd (1 : ZMod 4)).toAdd.val = 1 := rfl
      have hv2 : (Multiplicative.ofAdd (2 : ZMod 4)).toAdd.val = 2 := rfl
      have hv3 : (Multiplicative.ofAdd (3 : ZMod 4)).toAdd.val = 3 := rfl
      rw [h0, hv1', hv2, hv3]; simp [pow_succ]; norm_num [Complex.I_sq]
    rw [torsionNumber_def, hcardH, hsum]; norm_num
  exact ⟨hM, hirr, htr⟩

/-! #### 4.3 Quaternionic / Kramers-Type (`R = 4`) Witness on `ZMod 2` -/

/-- `2 × 2` symplectic corepresentation matrix map on `(Multiplicative (ZMod 2), ⊥)`
(`M 1 = 1` and `M (ofAdd 1) = single 0 1 (-1) + single 1 0 1`). -/
noncomputable def quaternionicTypeMatrix
    (g : Multiplicative (ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  by classical exact if g = 1 then 1 else Matrix.single 0 1 (-1) + Matrix.single 1 0 1

/-- Definitional expansion of `PaperLib.Antiunitary.quaternionicTypeMatrix`. -/
theorem quaternionicTypeMatrix_def (g : Multiplicative (ZMod 2)) :
    quaternionicTypeMatrix g =
      (by classical
        exact if g = 1 then 1 else Matrix.single 0 1 (-1) + Matrix.single 1 0 1) := (rfl)

/-- Value of `PaperLib.Antiunitary.quaternionicTypeMatrix` at `1`. -/
@[simp, grind =]
theorem quaternionicTypeMatrix_one : quaternionicTypeMatrix 1 = 1 := by
  classical simp [quaternionicTypeMatrix_def]

/-- Value of `PaperLib.Antiunitary.quaternionicTypeMatrix` at `Multiplicative.ofAdd 1`. -/
@[simp, grind =]
theorem quaternionicTypeMatrix_gen :
    quaternionicTypeMatrix (Multiplicative.ofAdd 1) =
      Matrix.single 0 1 (-1) + Matrix.single 1 0 1 := by
  classical
  have hne : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := by decide
  simp [quaternionicTypeMatrix_def, hne]

/-- Concrete **quaternionic / Kramers-type (`R = 4`) irreducible corepresentation witness** on
`(Multiplicative (ZMod 2), ⊥)` with `ω = typeINontrivialFactorSet`. -/
theorem quaternionicTypeCorep :
    IsUnitaryProjectiveCorep (⊥ : Subgroup (Multiplicative (ZMod 2))) quaternionicTypeMatrix
        typeINontrivialFactorSet ∧
      IsIrreducibleCorep (⊥ : Subgroup (Multiplicative (ZMod 2))) quaternionicTypeMatrix ∧
      torsionNumber (⊥ : Subgroup (Multiplicative (ZMod 2))) quaternionicTypeMatrix = 4 := by
  let S : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 (-1) + Matrix.single 1 0 1
  have hS_sq : S * S = -1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Matrix.single]
  have hS_conj : Sᴴ = -S := by ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.single]
  have hS_star : S.map star = S := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.single]
  have hZ2_cases : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := by decide
  have h11 : Multiplicative.ofAdd (1 : ZMod 2) * Multiplicative.ofAdd 1 = 1 := by decide
  have hnot : Multiplicative.ofAdd (1 : ZMod 2) ∉ (⊥ : Subgroup (Multiplicative (ZMod 2))) := by
    simp
  have hM : IsUnitaryProjectiveCorep (⊥ : Subgroup (Multiplicative (ZMod 2)))
      quaternionicTypeMatrix typeINontrivialFactorSet :=
    (isUnitaryProjectiveCorep_iff _ _ _).mpr
      ⟨zmodTwoBot_index, inferInstance,
      fun g ↦ by
        rcases hZ2_cases g with rfl | rfl
        · simp [OneMemClass.one_mem]
        · rw [quaternionicTypeMatrix_gen, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
          change S * Sᴴ = 1; rw [hS_conj, Matrix.mul_neg, hS_sq, neg_neg],
      quaternionicTypeMatrix_one,
      fun g₁ g₂ ↦ by
        rcases hZ2_cases g₁ with rfl | rfl <;> rcases hZ2_cases g₂ with rfl | rfl
        · simp
        · simp
        · simp [hnot]
        · rw [h11, quaternionicTypeMatrix_gen, quaternionicTypeMatrix_one,
            map_scalarAction_of_notMem hnot, typeINontrivialFactorSet_gen]
          change S * S.map star = (-1 : ℂ) • 1; rw [hS_star, hS_sq, neg_one_smul]⟩
  have hirr : IsIrreducibleCorep (⊥ : Subgroup (Multiplicative (ZMod 2)))
      quaternionicTypeMatrix := by
    rw [hM.isIrreducibleCorep_iff_forall_hermitianCorepCommutant_eq_smul_one]
    intro Γ hΓ
    obtain ⟨hΓ_herm, hΓ_comm⟩ := (mem_hermitianCorepCommutant_iff _ _ _).mp hΓ
    have hcomm := (mem_corepCommutant_iff _ _ _).mp hΓ_comm (Multiplicative.ofAdd 1)
    rw [quaternionicTypeMatrix_gen, map_scalarAction_of_notMem hnot] at hcomm
    have h00_real : star (Γ 0 0) = Γ 0 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΓ_herm.eq 0) 0
    have h11_eq : Γ 1 1 = Γ 0 0 := by
      have h' : star (Γ 0 0) = Γ 1 1 := by
        simpa [S, Matrix.mul_apply, Matrix.single] using congrFun (congrFun hcomm 1) 0
      exact (h00_real.symm.trans h').symm
    have h01_eq : Γ 0 1 = -star (Γ 1 0) := by
      simpa [S, Matrix.mul_apply, Matrix.single] using (congrFun (congrFun hcomm 0) 0).symm
    have h01_herm : star (Γ 0 1) = Γ 1 0 := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hΓ_herm.eq 1) 0
    have h01_zero : Γ 0 1 = 0 := by
      have h2 : (2 : ℂ) * Γ 0 1 = 0 := by
        rw [two_mul]; nth_rw 2 [h01_eq]; rw [← h01_herm, star_star, add_neg_cancel]
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have h10_zero : Γ 1 0 = 0 := by rw [← h01_herm, h01_zero, star_zero]
    have him : (Γ 0 0).im = 0 := by
      have h := congrArg Complex.im h00_real
      simp only [Complex.star_def, Complex.conj_im] at h; linarith
    have h00_C : Γ 0 0 = ((Γ 0 0).re : ℂ) := Complex.ext rfl (by simp [him])
    refine ⟨(Γ 0 0).re, ?_⟩
    ext i j; fin_cases i <;> fin_cases j
    · simpa using h00_C
    · simpa using h01_zero
    · simpa using h10_zero
    · simpa [h11_eq] using h00_C
  have htr : torsionNumber (⊥ : Subgroup (Multiplicative (ZMod 2))) quaternionicTypeMatrix = 4 := by
    have huniv : (Finset.univ : Finset (↥(⊥ : Subgroup (Multiplicative (ZMod 2))))) = {1} :=
      Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_univ _, fun ⟨x, hx⟩ _ ↦ Subtype.ext (Subgroup.mem_bot.mp hx)⟩
    rw [torsionNumber_def, show Fintype.card (↥(⊥ : Subgroup (Multiplicative (ZMod 2)))) = 1 by
      simp, huniv, Finset.sum_singleton]
    simp [Matrix.trace]; norm_num
  exact ⟨hM, hirr, htr⟩

end CorepWitnesses

end PaperLib.Antiunitary
