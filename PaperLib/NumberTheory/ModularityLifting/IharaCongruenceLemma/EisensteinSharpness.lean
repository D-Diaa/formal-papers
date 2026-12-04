module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.ArithmeticDegeneracy
public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.CongruenceModule

/-!
# Congruence Subgroup Presentations, Eisenstein Cocycles, and $p$-Adic Torsion Lifts

Under standard Lean axioms, building on `ArithmeticDegeneracy` and `CongruenceModule`, this module
establishes:
1. Explicit Euclidean presentations generating $\Gamma_1(3)$ (`{T, L_3}`) and $\Gamma_1(5)$
   (`{T, L_5, M_5}`), together with universal integer torsion bounds annihilating
   $H^1(\Gamma_1(3, \mathbb{Z}[1/2]), A)$ by $9$ and $H^1(\Gamma_1(5, \mathbb{Z}[1/3]), A)$ by
   $20$ for every trivial coefficient module $A$,
2. The explicit Eisenstein upper-right entry $1$-cocycle
   $\gamma \mapsto \pi_{N,\ell}(\gamma_{0,1})$ on $\Gamma_1(N, \mathbb{Z}[1/\ell])$ for coprime
   $(N, \ell)$, whose cohomology class restricts nontrivially to $\Gamma_1(N)$ whenever $N > 1$, and
3. Explicit $p$-adic torsion $1$-cocycle lifts into $\mathbb{Z}_p / p\mathbb{Z}_p$, injective
   mod-$p$ oldspace lattice embeddings into $H^1(\Gamma_1(N), \mathbb{Z}_p / p\mathbb{Z}_p)^2$, and
   orthogonal-sum self-dual pairings on $M \times M$.

## Canonical references

- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*, Invent. Math. 100,
  431–476 (§3–7).
- J. Mennicke (1967), *On Ihara's modular group*, Invent. Math. 4, 202–228.
- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics, Chapter II, §1.4.
-/

@[expose] public section

open scoped MatrixGroups Pointwise
open ModularityLifting.IharaCongruence.SemidirectCocycle
open ModularityLifting.IharaCongruence.AmalgamatedCohomology
open ModularityLifting.IharaCongruence.TreeAmalgam
open ModularityLifting.IharaCongruence.CongruenceAmalgam
open ModularityLifting.IharaCongruence.CongruenceModule
open ModularityLifting.IharaCongruence.ArithmeticDegeneracy

namespace ModularityLifting.IharaCongruence.EisensteinSharpness

/-! ### 1. Euclidean Generation of `Γ₁(3)` and `Γ₁(5)` and Amalgam Torsion Annihilation -/

section CongruencePresentations

private theorem sl2_ext_entries {R : Type*} [CommRing R] {A B : SL(2, R)}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) : A = B := by
  ext i j
  fin_cases i
  · fin_cases j
    · exact h00
    · exact h01
  · fin_cases j
    · exact h10
    · exact h11

private def mkSL2Int (a b c d : ℤ) (hdet : a * d - b * c = 1) : SL(2, ℤ) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by
    rw [Matrix.det_fin_two_of]
    exact hdet⟩

private theorem sl2Int_det (g : SL(2, ℤ)) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2Int_mul_00 (A B : SL(2, ℤ)) : (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  change (A.1 * B.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Int_mul_01 (A B : SL(2, ℤ)) : (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  change (A.1 * B.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Int_mul_10 (A B : SL(2, ℤ)) : (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  change (A.1 * B.1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2Int_mul_11 (A B : SL(2, ℤ)) : (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  change (A.1 * B.1) 1 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem exists_nearest_int_quot (a b : ℤ) (hb : b ≠ 0) :
    ∃ q : ℤ, 2 * (a - q * b).natAbs ≤ b.natAbs := by
  let q₀ := a / b
  let r₀ := a % b
  have hdiv : b * q₀ + r₀ = a := Int.mul_ediv_add_emod a b
  have hr_nonneg : 0 ≤ r₀ := Int.emod_nonneg a hb
  have hr_lt : r₀ < (b.natAbs : ℤ) := Int.emod_lt a hb
  by_cases h2 : 2 * r₀ ≤ (b.natAbs : ℤ)
  · refine ⟨q₀, ?_⟩
    have heq : a - q₀ * b = r₀ := by linear_combination -hdiv
    rw [heq]
    omega
  · by_cases hb_pos : 0 < b
    · refine ⟨q₀ + 1, ?_⟩
      have heq : a - (q₀ + 1) * b = r₀ - b := by linear_combination -hdiv
      rw [heq]
      omega
    · refine ⟨q₀ - 1, ?_⟩
      have heq : a - (q₀ - 1) * b = r₀ + b := by linear_combination -hdiv
      rw [heq]
      omega

private def lowerZPowMat (N : ℤ) (k : ℤ) : SL(2, ℤ) :=
  mkSL2Int 1 0 (k * N) 1 (by ring)

private theorem lowerZPowMat_zpow (N : ℤ) (k : ℤ) :
    (mkSL2Int 1 0 N 1 (by ring)) ^ k = lowerZPowMat N k := by
  have hmulL : ∀ a b : ℤ, lowerZPowMat N a * lowerZPowMat N b = lowerZPowMat N (a + b) := by
    intro a b
    apply sl2_ext_entries
    · rw [sl2Int_mul_00]
      simp [lowerZPowMat, mkSL2Int]
    · rw [sl2Int_mul_01]
      simp [lowerZPowMat, mkSL2Int]
    · rw [sl2Int_mul_10]
      simp only [lowerZPowMat, mkSL2Int, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      ring
    · rw [sl2Int_mul_11]
      simp [lowerZPowMat, mkSL2Int]
  have h1 : mkSL2Int 1 0 N 1 (by ring) = lowerZPowMat N 1 := by
    apply sl2_ext_entries
    · rfl
    · rfl
    · simp [lowerZPowMat, mkSL2Int]
    · rfl
  have hinv : (lowerZPowMat N 1)⁻¹ = lowerZPowMat N (-1) := by
    apply mul_left_cancel (a := lowerZPowMat N 1)
    rw [mul_inv_cancel, hmulL, add_neg_cancel]
    apply sl2_ext_entries
    · rfl
    · rfl
    · simp [lowerZPowMat, mkSL2Int]
    · rfl
  rw [h1]
  induction k with
  | zero =>
    rw [zpow_zero]
    apply sl2_ext_entries
    · rfl
    · rfl
    · simp [lowerZPowMat, mkSL2Int]
    · rfl
  | succ n ih =>
    rw [zpow_add, zpow_one, ih, hmulL]
  | pred n ih =>
    have hsub : -(n : ℤ) - 1 = -(n : ℤ) + (-1) := rfl
    rw [hsub, zpow_add, zpow_neg_one, ih, hinv, hmulL]

private theorem gamma1_eq_T_zpow_of_c_eq_zero {N : ℕ} (hN : 2 < N) {g : SL(2, ℤ)}
    (hg : g ∈ CongruenceSubgroup.Gamma1 N) (hc : g 1 0 = 0) :
    g = ModularGroup.T ^ (g 0 1) := by
  have hdet := sl2Int_det g
  rw [hc, mul_zero, sub_zero] at hdet
  rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨g 1 1, hdet⟩) with ha1 | ha_neg
  · have hd1 : g 1 1 = 1 := by linear_combination hdet - g 1 1 * ha1
    apply sl2_ext_entries
    · rw [ModularGroup.coe_T_zpow]
      exact ha1
    · rw [ModularGroup.coe_T_zpow]
      rfl
    · rw [ModularGroup.coe_T_zpow]
      exact hc
    · rw [ModularGroup.coe_T_zpow]
      exact hd1
  · exfalso
    obtain ⟨h00, _, _⟩ := (CongruenceSubgroup.Gamma1_mem N g).mp hg
    rw [ha_neg, Int.cast_neg, Int.cast_one] at h00
    have h2 : ((2 : ℕ) : ZMod N) = 0 := by
      have hsub : ((1 : ZMod N) - (-1 : ZMod N)) = 0 := sub_eq_zero.mpr h00.symm
      simpa [sub_neg_eq_add, one_add_one_eq_two] using hsub
    have hdvd : N ∣ 2 := (ZMod.natCast_eq_zero_iff 2 N).mp h2
    exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hN hdvd

/-- Upper parabolic generator `T = [[1, 1], [0, 1]]` inside `Γ₁(3)`. -/
def genT3 : CongruenceSubgroup.Gamma1 3 :=
  ⟨ModularGroup.T, by
    rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
    exact ⟨by decide, by decide, by decide⟩⟩

/-- Lower unipotent generator `L_3 = [[1, 0], [3, 1]]` inside `Γ₁(3)`. -/
def genL3 : CongruenceSubgroup.Gamma1 3 :=
  ⟨ModularGroup.S⁻¹ * ModularGroup.T ^ (-3 : ℤ) * ModularGroup.S, by
    rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by decide, by decide, by decide⟩⟩

/-- Order-`3` elliptic relation `(T L_3⁻¹)³ = 1` in `Γ₁(3)`. -/
theorem genT3_mul_genL3_inv_cube : (genT3 * genL3⁻¹) ^ 3 = 1 :=
  Subtype.ext (by decide)

/-- **Euclidean Generation of `Γ₁(3)`**: `Γ₁(3)` is generated by `genT3` and `genL3`. -/
theorem gamma1_three_closure :
    Subgroup.closure ({genT3, genL3} : Set (CongruenceSubgroup.Gamma1 3)) = ⊤ := by
  let K := Subgroup.closure ({genT3, genL3} : Set (CongruenceSubgroup.Gamma1 3))
  have hT : genT3 ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hL : genL3 ∈ K :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hL3_coe : genL3.1 = mkSL2Int 1 0 3 1 (by ring) := by decide
  suffices hmain : ∀ n : ℕ, ∀ g : CongruenceSubgroup.Gamma1 3, (g.1 1 0).natAbs = n → g ∈ K by
    rw [eq_top_iff]
    intro g _
    exact hmain (g.1 1 0).natAbs g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hn
    by_cases hc : g.1 1 0 = 0
    · have hg_eq : g = genT3 ^ (g.1 0 1) :=
        Subtype.ext (gamma1_eq_T_zpow_of_c_eq_zero (by decide : 2 < 3) g.2 hc)
      rw [hg_eq]
      exact K.zpow_mem hT (g.1 0 1)
    · obtain ⟨q, hq⟩ := exists_nearest_int_quot (g.1 0 0) (g.1 1 0) hc
      let g₁ := genT3 ^ (-q) * g
      have hg₁_00 : g₁.1 0 0 = g.1 0 0 - q * g.1 1 0 := by
        change (ModularGroup.T ^ (-q) * g.1) 0 0 = _
        rw [sl2Int_mul_00, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hg₁_10 : g₁.1 1 0 = g.1 1 0 := by
        change (ModularGroup.T ^ (-q) * g.1) 1 0 = _
        rw [sl2Int_mul_10, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have ha₁_ne : g₁.1 0 0 ≠ 0 := by
        intro ha0
        have h00 := ((CongruenceSubgroup.Gamma1_mem 3 g₁.1).mp g₁.2).1
        rw [ha0] at h00
        exact absurd h00 (by decide)
      obtain ⟨k, hk⟩ :=
        exists_nearest_int_quot (g₁.1 1 0) (3 * g₁.1 0 0) (mul_ne_zero (by decide) ha₁_ne)
      let g₂ := genL3 ^ (-k) * g₁
      have hg₂_10 : g₂.1 1 0 = g₁.1 1 0 - k * (3 * g₁.1 0 0) := by
        change ((genL3.1 ^ (-k)) * g₁.1) 1 0 = _
        rw [hL3_coe, lowerZPowMat_zpow, sl2Int_mul_10]
        simp only [lowerZPowMat, mkSL2Int, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring
      have hlt : (g₂.1 1 0).natAbs < n := by
        rw [← hn, ← hg₁_10, hg₂_10]
        rw [← hg₁_00, ← hg₁_10] at hq
        have hc₁_ne : g₁.1 1 0 ≠ 0 := by rwa [hg₁_10]
        have h3abs : (3 * g₁.1 0 0).natAbs = 3 * (g₁.1 0 0).natAbs := by omega
        rw [h3abs] at hk
        omega
      have hg₂_mem : g₂ ∈ K := ih (g₂.1 1 0).natAbs hlt g₂ rfl
      have hg_rec : g = genT3 ^ q * (genL3 ^ k * g₂) := by
        dsimp only [g₂, g₁]
        group
      rw [hg_rec]
      exact K.mul_mem (K.zpow_mem hT q) (K.mul_mem (K.zpow_mem hL k) hg₂_mem)

/-- **Universal `9`-Torsion Bound on `H¹(Γ₁(3, ℤ[1/2]), A)`**:
every cohomology class in `CohomologyH1 R ↥(Gamma1ZInv 3 2) (TrivialActionModule A)` is killed by
`9`. -/
theorem nine_smul_cohomologyH1_gamma1ZInv_three_two_eq_zero {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A]
    (z : CohomologyH1 R ↥(Gamma1ZInv 3 2) (TrivialActionModule A)) :
    (9 : ℕ) • z = 0 := by
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  rw [← map_nsmul]
  suffices hc9 : (9 : ℕ) • c = 0 by rw [hc9, map_zero]
  let c₀ := resCocycle (gamma1StdEmb 3 2) c
  let c₁ := resCocycle (gamma1ConjEmb 3 2) c
  let x₀ := c₀ genT3
  let y₀ := c₀ genL3⁻¹
  let x₁ := c₁ genT3
  let y₁ := c₁ genL3⁻¹
  have hrel0 : (3 : ℕ) • (x₀ + y₀) = 0 := by
    have hmul : c₀ (genT3 * genL3⁻¹) = x₀ + y₀ := c₀.map_mul_cocycle genT3 genL3⁻¹
    rw [← hmul, ← trivial_cocycle_pow TrivialActionModule.trivial_smul c₀ _ 3,
      genT3_mul_genL3_inv_cube, c₀.map_one]
  have hrel1 : (3 : ℕ) • (x₁ + y₁) = 0 := by
    have hmul : c₁ (genT3 * genL3⁻¹) = x₁ + y₁ := c₁.map_mul_cocycle genT3 genL3⁻¹
    rw [← hmul, ← trivial_cocycle_pow TrivialActionModule.trivial_smul c₁ _ 3,
      genT3_mul_genL3_inv_cube, c₁.map_one]
  have hcompat :
      ∀ h : ↥(CongruenceSubgroup.Gamma1 3 ⊓ CongruenceSubgroup.Gamma0 2),
        c₀ (gamma1InfIncl 3 2 h) = c₁ (gamma1SwapHom 3 2 (by decide) h) := by
    intro h
    change c (gamma1StdEmb 3 2 (gamma1InfIncl 3 2 h)) =
      c (gamma1ConjEmb 3 2 (gamma1SwapHom 3 2 (by decide) h))
    refine congrArg c (Subtype.ext ?_)
    exact sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom 2 ⟨h.1, h.2.2⟩
  have ht0 : x₀ - (2 : ℕ) • x₁ = 0 := by
    let hT : ↥(CongruenceSubgroup.Gamma1 3 ⊓ CongruenceSubgroup.Gamma0 2) :=
      ⟨genT3.1, ⟨genT3.2, (mem_gamma0_iff_dvd).mpr ⟨0, by decide⟩⟩⟩
    have hsw : gamma1SwapHom 3 2 (by decide) hT = genT3 * genT3 := Subtype.ext (by decide)
    have heq := hcompat hT
    change x₀ = c₁ (gamma1SwapHom 3 2 (by decide) hT) at heq
    rw [hsw, c₁.map_mul_cocycle, TrivialActionModule.trivial_smul, ← two_nsmul] at heq
    exact sub_eq_zero.mpr heq
  have ht1 : (2 : ℕ) • y₀ - y₁ = 0 := by
    let hL : ↥(CongruenceSubgroup.Gamma1 3 ⊓ CongruenceSubgroup.Gamma0 2) :=
      ⟨(genL3⁻¹ * genL3⁻¹).1,
        ⟨(genL3⁻¹ * genL3⁻¹).2, (mem_gamma0_iff_dvd).mpr ⟨-3, by decide⟩⟩⟩
    have hinf : gamma1InfIncl 3 2 hL = genL3⁻¹ * genL3⁻¹ := rfl
    have hsw : gamma1SwapHom 3 2 (by decide) hL = genL3⁻¹ := Subtype.ext (by decide)
    have heq := hcompat hL
    rw [hinf, hsw, c₀.map_mul_cocycle, TrivialActionModule.trivial_smul, ← two_nsmul] at heq
    exact sub_eq_zero.mpr heq
  have hx₀ : (9 : ℕ) • x₀ = 0 := by
    calc
      (9 : ℕ) • x₀ = 4 • ((3 : ℕ) • (x₀ + y₀)) - 2 • ((3 : ℕ) • (x₁ + y₁)) -
          3 • (x₀ - (2 : ℕ) • x₁) - 6 • ((2 : ℕ) • y₀ - y₁) := by abel
      _ = 0 := by simp only [hrel0, hrel1, ht0, ht1, smul_zero, sub_zero]
  have hy₀ : (9 : ℕ) • y₀ = 0 := by
    calc
      (9 : ℕ) • y₀ = 3 • ((3 : ℕ) • (x₀ + y₀)) - (9 : ℕ) • x₀ := by abel
      _ = 0 := by simp only [hrel0, hx₀, smul_zero, sub_zero]
  have hx₁ : (9 : ℕ) • x₁ = 0 := by
    calc
      (9 : ℕ) • x₁ = 2 • ((3 : ℕ) • (x₀ + y₀)) - (3 : ℕ) • (x₁ + y₁) -
          6 • (x₀ - (2 : ℕ) • x₁) - 3 • ((2 : ℕ) • y₀ - y₁) := by abel
      _ = 0 := by simp only [hrel0, hrel1, ht0, ht1, smul_zero, sub_zero]
  have hy₁ : (9 : ℕ) • y₁ = 0 := by
    calc
      (9 : ℕ) • y₁ = 3 • ((3 : ℕ) • (x₁ + y₁)) - (9 : ℕ) • x₁ := by abel
      _ = 0 := by simp only [hrel1, hx₁, smul_zero, sub_zero]
  have hc₀_zero : (9 : ℕ) • c₀ = 0 := by
    have hle : Subgroup.closure ({genT3, genL3} : Set (CongruenceSubgroup.Gamma1 3)) ≤
        ((9 : ℕ) • c₀).kerSubgroup := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hx₀
      · rw [← inv_inv genL3]
        exact (((9 : ℕ) • c₀).kerSubgroup).inv_mem hy₀
    rw [gamma1_three_closure] at hle
    exact OneCocycle.ext fun g => hle (Subgroup.mem_top g)
  have hc₁_zero : (9 : ℕ) • c₁ = 0 := by
    have hle : Subgroup.closure ({genT3, genL3} : Set (CongruenceSubgroup.Gamma1 3)) ≤
        ((9 : ℕ) • c₁).kerSubgroup := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl)
      · exact hx₁
      · rw [← inv_inv genL3]
        exact (((9 : ℕ) • c₁).kerSubgroup).inv_mem hy₁
    rw [gamma1_three_closure] at hle
    exact OneCocycle.ext fun g => hle (Subgroup.mem_top g)
  have hgen := sup_eq_top_of_subgroupAmalgam_surjective
    (gamma1_subgroupAmalgamToAmbient_bijective Nat.prime_two (by decide : Nat.Coprime 3 2)).2
  refine cocycle_eq_zero_of_res_sup_eq_top hgen ((9 : ℕ) • c) ?_ ?_
  · exact OneCocycle.ext fun ⟨_, ⟨g, rfl⟩⟩ => congrArg (fun d => d g) hc₀_zero
  · exact OneCocycle.ext fun ⟨_, ⟨g, rfl⟩⟩ => congrArg (fun d => d g) hc₁_zero

/-- Upper parabolic generator `T = [[1, 1], [0, 1]]` inside `Γ₁(5)`. -/
def genT5 : CongruenceSubgroup.Gamma1 5 :=
  ⟨ModularGroup.T, by
    rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
    exact ⟨by decide, by decide, by decide⟩⟩

/-- Lower unipotent generator `L_5 = [[1, 0], [5, 1]]` inside `Γ₁(5)`. -/
def genL5 : CongruenceSubgroup.Gamma1 5 :=
  ⟨ModularGroup.S⁻¹ * ModularGroup.T ^ (-5 : ℤ) * ModularGroup.S, by
    rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by decide, by decide, by decide⟩⟩

/-- Third free-rank-`3` Schreier generator `M_5 = [[-9, 4], [20, -9]]` inside `Γ₁(5)`. -/
def genM5 : CongruenceSubgroup.Gamma1 5 :=
  ⟨ModularGroup.T⁻¹ * (ModularGroup.S⁻¹ * ModularGroup.T ^ (-2 : ℤ) * ModularGroup.S) *
      ModularGroup.T ^ (-5 : ℤ) * (ModularGroup.S⁻¹ * ModularGroup.T ^ (2 : ℤ) * ModularGroup.S),
    by
      rw [CongruenceSubgroup.Gamma1_mem]
      exact ⟨by decide, by decide, by decide⟩⟩

/-- Explicit matrix entries of `genM5⁻¹ = [[-9, -4], [-20, -9]]`, together with off-diagonal
entries of `genT5` and `genL5`. -/
theorem genM5_inv_coe :
    ((genM5⁻¹ : CongruenceSubgroup.Gamma1 5).1 0 0 = -9 ∧
      (genM5⁻¹ : CongruenceSubgroup.Gamma1 5).1 0 1 = -4 ∧
      (genM5⁻¹ : CongruenceSubgroup.Gamma1 5).1 1 0 = -20 ∧
      (genM5⁻¹ : CongruenceSubgroup.Gamma1 5).1 1 1 = -9) ∧
      (genT5 : SL(2, ℤ)) 0 1 = 1 ∧
      (genL5 : SL(2, ℤ)) 1 0 = 5 :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, by decide, by decide⟩

/-- **Euclidean Generation of `Γ₁(5)`**: `Γ₁(5)` is generated by `{genT5, genL5, genM5}`. -/
theorem gamma1_five_closure :
    Subgroup.closure ({genT5, genL5, genM5} : Set (CongruenceSubgroup.Gamma1 5)) = ⊤ := by
  let K := Subgroup.closure ({genT5, genL5, genM5} : Set (CongruenceSubgroup.Gamma1 5))
  have hT : genT5 ∈ K := Subgroup.subset_closure (Set.mem_insert _ _)
  have hL : genL5 ∈ K := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hM : genM5 ∈ K :=
    Subgroup.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have hL5_coe : genL5.1 = mkSL2Int 1 0 5 1 (by ring) := by decide
  have hM5_coe : genM5.1 = mkSL2Int (-9) 4 20 (-9) (by ring) := by decide
  suffices hmain : ∀ n : ℕ, ∀ g : CongruenceSubgroup.Gamma1 5, (g.1 1 0).natAbs = n → g ∈ K by
    rw [eq_top_iff]
    intro g _
    exact hmain (g.1 1 0).natAbs g rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro g hn
    by_cases hc : g.1 1 0 = 0
    · have hg_eq : g = genT5 ^ (g.1 0 1) :=
        Subtype.ext (gamma1_eq_T_zpow_of_c_eq_zero (by decide : 2 < 5) g.2 hc)
      rw [hg_eq]
      exact K.zpow_mem hT (g.1 0 1)
    · obtain ⟨q, hq⟩ := exists_nearest_int_quot (g.1 0 0) (g.1 1 0) hc
      let g₁ := genT5 ^ (-q) * g
      let a₁ : ℤ := g₁.1 0 0
      let c₁ : ℤ := g₁.1 1 0
      have hg₁_00 : a₁ = g.1 0 0 - q * g.1 1 0 := by
        change (ModularGroup.T ^ (-q) * g.1) 0 0 = _
        rw [sl2Int_mul_00, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have hg₁_10 : c₁ = g.1 1 0 := by
        change (ModularGroup.T ^ (-q) * g.1) 1 0 = _
        rw [sl2Int_mul_10, ModularGroup.coe_T_zpow]
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      have ha₁_mod : (a₁ : ZMod 5) = 1 :=
        ((CongruenceSubgroup.Gamma1_mem 5 g₁.1).mp g₁.2).1
      have hc₁_mod : (c₁ : ZMod 5) = 0 :=
        ((CongruenceSubgroup.Gamma1_mem 5 g₁.1).mp g₁.2).2.2
      have hc₁_dvd : (5 : ℤ) ∣ c₁ :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd c₁ 5).mp hc₁_mod
      have ha₁_dvd : (5 : ℤ) ∣ (a₁ - 1) := by
        refine (ZMod.intCast_zmod_eq_zero_iff_dvd (a₁ - 1) 5).mp ?_
        rw [Int.cast_sub, Int.cast_one, ha₁_mod, sub_self]
      have ha₁_ne : a₁ ≠ 0 := by
        intro ha0
        rw [ha0] at ha₁_mod
        exact absurd ha₁_mod (by decide)
      have hq_strict : 2 * a₁.natAbs < c₁.natAbs := by
        rw [← hg₁_00, ← hg₁_10] at hq
        obtain ⟨m, hm⟩ := hc₁_dvd
        obtain ⟨u, hu⟩ := ha₁_dvd
        omega
      by_cases hcase : 5 * a₁.natAbs < 2 * c₁.natAbs
      · obtain ⟨k, hk⟩ :=
          exists_nearest_int_quot c₁ (5 * a₁) (mul_ne_zero (by decide) ha₁_ne)
        let g₂ := genL5 ^ (-k) * g₁
        have hg₂_10 : g₂.1 1 0 = c₁ - k * (5 * a₁) := by
          change ((genL5.1 ^ (-k)) * g₁.1) 1 0 = _
          rw [hL5_coe, lowerZPowMat_zpow, sl2Int_mul_10]
          simp only [lowerZPowMat, mkSL2Int, Matrix.of_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          dsimp only [a₁, c₁]
          ring
        have hlt : (g₂.1 1 0).natAbs < n := by
          rw [← hn, ← hg₁_10, hg₂_10]
          have h5abs : (5 * a₁).natAbs = 5 * a₁.natAbs := by omega
          rw [h5abs] at hk
          omega
        have hg₂_mem : g₂ ∈ K := ih (g₂.1 1 0).natAbs hlt g₂ rfl
        have hg_rec : g = genT5 ^ q * (genL5 ^ k * g₂) := by
          dsimp only [g₂, g₁]
          group
        rw [hg_rec]
        exact K.mul_mem (K.zpow_mem hT q) (K.mul_mem (K.zpow_mem hL k) hg₂_mem)
      · have hcase_strict : 2 * c₁.natAbs < 5 * a₁.natAbs := by
          by_contra hnot2
          have heq5 : 2 * c₁.natAbs = 5 * a₁.natAbs := by omega
          have hdet₁ : a₁ * g₁.1 1 1 - g₁.1 0 1 * c₁ = 1 := sl2Int_det g₁.1
          obtain ⟨u, hu⟩ := ha₁_dvd
          have h2dvd : ∃ w : ℤ, a₁ = 2 * w ∧ (c₁ = 5 * w ∨ c₁ = -5 * w) :=
            ⟨a₁ / 2, by omega, by omega⟩
          obtain ⟨w, hw_a, hw_c | hw_c⟩ := h2dvd
          · have h1 : w * (2 * g₁.1 1 1 - 5 * g₁.1 0 1) = 1 := by
              rw [hw_a, hw_c] at hdet₁
              linear_combination hdet₁
            rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, h1⟩) with rfl | rfl
            · omega
            · omega
          · have h1 : w * (2 * g₁.1 1 1 + 5 * g₁.1 0 1) = 1 := by
              rw [hw_a, hw_c] at hdet₁
              linear_combination hdet₁
            rcases Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨_, h1⟩) with rfl | rfl
            · omega
            · omega
        by_cases hsign : (0 < a₁ ∧ 0 < c₁) ∨ (a₁ < 0 ∧ c₁ < 0)
        · let g₂ := genM5 * g₁
          have hg₂_10 : g₂.1 1 0 = 20 * a₁ - 9 * c₁ := by
            change (genM5.1 * g₁.1) 1 0 = _
            rw [hM5_coe, sl2Int_mul_10]
            simp only [mkSL2Int, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
            dsimp only [a₁, c₁]
            ring
          have hlt : (g₂.1 1 0).natAbs < n := by
            rw [← hn, ← hg₁_10, hg₂_10]
            omega
          have hg₂_mem : g₂ ∈ K := ih (g₂.1 1 0).natAbs hlt g₂ rfl
          have hg_rec : g = genT5 ^ q * (genM5⁻¹ * g₂) := by
            dsimp only [g₂, g₁]
            group
          rw [hg_rec]
          exact K.mul_mem (K.zpow_mem hT q) (K.mul_mem (K.inv_mem hM) hg₂_mem)
        · let g₂ := genM5⁻¹ * g₁
          have hg₂_10 : g₂.1 1 0 = -20 * a₁ - 9 * c₁ := by
            change ((genM5⁻¹ : CongruenceSubgroup.Gamma1 5).1 * g₁.1) 1 0 = _
            rw [sl2Int_mul_10, genM5_inv_coe.1.2.2.1, genM5_inv_coe.1.2.2.2]
            dsimp only [a₁, c₁]
            ring
          have hlt : (g₂.1 1 0).natAbs < n := by
            rw [← hn, ← hg₁_10, hg₂_10]
            have hc₁_ne : c₁ ≠ 0 := by rwa [hg₁_10]
            omega
          have hg₂_mem : g₂ ∈ K := ih (g₂.1 1 0).natAbs hlt g₂ rfl
          have hg_rec : g = genT5 ^ q * (genM5 * g₂) := by
            dsimp only [g₂, g₁]
            group
          rw [hg_rec]
          exact K.mul_mem (K.zpow_mem hT q) (K.mul_mem hM hg₂_mem)

/-- **Universal `20`-Torsion Bound on `H¹(Γ₁(5, ℤ[1/3]), A)`**:
every cohomology class in `CohomologyH1 R ↥(Gamma1ZInv 5 3) (TrivialActionModule A)` is killed by
`20`. -/
theorem twenty_smul_cohomologyH1_gamma1ZInv_five_three_eq_zero {R A : Type*} [CommRing R]
    [AddCommGroup A] [Module R A]
    (z : CohomologyH1 R ↥(Gamma1ZInv 5 3) (TrivialActionModule A)) :
    (20 : ℕ) • z = 0 := by
  obtain ⟨c, rfl⟩ := mkH1_surjective z
  rw [← map_nsmul]
  suffices hc20 : (20 : ℕ) • c = 0 by rw [hc20, map_zero]
  let c₀ := resCocycle (gamma1StdEmb 5 3) c
  let c₁ := resCocycle (gamma1ConjEmb 5 3) c
  let x₀ := c₀ genT5
  let y₀ := c₀ genL5
  let z₀ := c₀ genM5
  let x₁ := c₁ genT5
  let y₁ := c₁ genL5
  let z₁ := c₁ genM5
  have hcompat :
      ∀ (w₀ w₁ : CongruenceSubgroup.Gamma1 5) (hw₀ : w₀.1 ∈ CongruenceSubgroup.Gamma0 3),
        gamma0SwapHom 3 ⟨w₀.1, hw₀⟩ = w₁.1 → c₀ w₀ = c₁ w₁ := by
    intro w₀ w₁ hw₀ hsw
    let h : ↥(CongruenceSubgroup.Gamma1 5 ⊓ CongruenceSubgroup.Gamma0 3) :=
      ⟨w₀.1, ⟨w₀.2, hw₀⟩⟩
    have hw₀_eq : w₀ = gamma1InfIncl 5 3 h := rfl
    have hw₁_eq : w₁ = gamma1SwapHom 5 3 (by decide) h := Subtype.ext hsw.symm
    rw [hw₀_eq, hw₁_eq]
    change c (gamma1StdEmb 5 3 (gamma1InfIncl 5 3 h)) =
      c (gamma1ConjEmb 5 3 (gamma1SwapHom 5 3 (by decide) h))
    refine congrArg c (Subtype.ext ?_)
    exact sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom 3 ⟨h.1, h.2.2⟩
  have mc_inv : ∀ (d : OneCocycle R ↥(CongruenceSubgroup.Gamma1 5) (TrivialActionModule A))
      (g : CongruenceSubgroup.Gamma1 5), d g⁻¹ = -d g := fun d g => by
    rw [d.map_inv, TrivialActionModule.trivial_smul]
  have hr0 : x₀ - 3 • x₁ = 0 := by
    have heq := hcompat genT5 (genT5 * (genT5 * genT5))
      ((mem_gamma0_iff_dvd).mpr ⟨0, by decide⟩) (by decide)
    rw [c₁.map_mul_cocycle, c₁.map_mul_cocycle, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul] at heq
    calc
      x₀ - 3 • x₁ = x₀ - (x₁ + (x₁ + x₁)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hr1 : 3 • y₀ - y₁ = 0 := by
    have heq := hcompat (genL5 * (genL5 * genL5)) genL5
      ((mem_gamma0_iff_dvd).mpr ⟨5, by decide⟩) (by decide)
    rw [c₀.map_mul_cocycle, c₀.map_mul_cocycle, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul] at heq
    calc
      3 • y₀ - y₁ = (y₀ + (y₀ + y₀)) - y₁ := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hr2 : -x₀ + 2 • y₀ - 2 • x₁ + y₁ = 0 := by
    have heq := hcompat (genL5 * (genT5⁻¹ * genL5)) (genT5 * (genL5⁻¹ * genT5))
      ((mem_gamma0_iff_dvd).mpr ⟨-5, by decide⟩) (by decide)
    rw [c₀.map_mul_cocycle, c₀.map_mul_cocycle, c₁.map_mul_cocycle, c₁.map_mul_cocycle,
      TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      mc_inv c₀ genT5, mc_inv c₁ genL5] at heq
    calc
      -x₀ + 2 • y₀ - 2 • x₁ + y₁ = (y₀ + (-x₀ + y₀)) - (x₁ + (-y₁ + x₁)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hr3 : -2 • y₀ - z₀ + 2 • x₁ + 2 • y₁ = 0 := by
    have heq := hcompat (genL5⁻¹ * (genM5⁻¹ * genL5⁻¹))
      (genT5⁻¹ * (genL5⁻¹ * (genL5⁻¹ * genT5⁻¹)))
      ((mem_gamma0_iff_dvd).mpr ⟨-10, by decide⟩) (by decide)
    rw [c₀.map_mul_cocycle, c₀.map_mul_cocycle, c₁.map_mul_cocycle, c₁.map_mul_cocycle,
      c₁.map_mul_cocycle, TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, mc_inv c₀ genL5, mc_inv c₀ genM5,
      mc_inv c₁ genT5, mc_inv c₁ genL5] at heq
    calc
      -2 • y₀ - z₀ + 2 • x₁ + 2 • y₁ =
          (-y₀ + (-z₀ + -y₀)) - (-x₁ + (-y₁ + (-y₁ + -x₁))) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hr4 : -2 • x₀ - 2 • y₀ + 2 • x₁ + z₁ = 0 := by
    have heq := hcompat (genL5⁻¹ * (genT5⁻¹ * (genT5⁻¹ * genL5⁻¹)))
      (genT5⁻¹ * (genM5⁻¹ * genT5⁻¹))
      ((mem_gamma0_iff_dvd).mpr ⟨-20, by decide⟩) (by decide)
    rw [c₀.map_mul_cocycle, c₀.map_mul_cocycle, c₀.map_mul_cocycle, c₁.map_mul_cocycle,
      c₁.map_mul_cocycle, TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, mc_inv c₀ genL5, mc_inv c₀ genT5,
      mc_inv c₁ genT5, mc_inv c₁ genM5] at heq
    calc
      -2 • x₀ - 2 • y₀ + 2 • x₁ + z₁ =
          (-y₀ + (-x₀ + (-x₀ + -y₀))) - (-x₁ + (-z₁ + -x₁)) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hr5 : -y₀ - 2 • z₀ - x₁ - 2 • y₁ = 0 := by
    have heq := hcompat (genM5⁻¹ * (genL5⁻¹ * genM5⁻¹))
      (genT5 * (genL5 * (genT5⁻¹ * (genL5 * genT5))))
      ((mem_gamma0_iff_dvd).mpr ⟨-15, by decide⟩) (by decide)
    rw [c₀.map_mul_cocycle, c₀.map_mul_cocycle, c₁.map_mul_cocycle, c₁.map_mul_cocycle,
      c₁.map_mul_cocycle, c₁.map_mul_cocycle, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, TrivialActionModule.trivial_smul,
      TrivialActionModule.trivial_smul, mc_inv c₀ genM5, mc_inv c₀ genL5,
      mc_inv c₁ genT5] at heq
    calc
      -y₀ - 2 • z₀ - x₁ - 2 • y₁ =
          (-z₀ + (-y₀ + -z₀)) - (x₁ + (y₁ + (-x₁ + (y₁ + x₁)))) := by abel
      _ = 0 := sub_eq_zero.mpr heq
  have hx₀ : (20 : ℕ) • x₀ = 0 := by
    calc
      (20 : ℕ) • x₀ = 11 • (x₀ - 3 • x₁) + 9 • (3 • y₀ - y₁) -
          9 • (-x₀ + 2 • y₀ - 2 • x₁ + y₁) + 6 • (-2 • y₀ - z₀ + 2 • x₁ + 2 • y₁) -
          3 • (-y₀ - 2 • z₀ - x₁ - 2 • y₁) := by abel
      _ = 0 := by simp only [hr0, hr1, hr2, hr3, hr5, smul_zero, add_zero, sub_zero]
  have hy₀ : (20 : ℕ) • y₀ = 0 := by
    calc
      (20 : ℕ) • y₀ = (x₀ - 3 • x₁) + 7 • (3 • y₀ - y₁) +
          (-x₀ + 2 • y₀ - 2 • x₁ + y₁) + 2 • (-2 • y₀ - z₀ + 2 • x₁ + 2 • y₁) -
          (-y₀ - 2 • z₀ - x₁ - 2 • y₁) := by abel
      _ = 0 := by simp only [hr0, hr1, hr2, hr3, hr5, smul_zero, add_zero, sub_zero]
  have hz₀ : (20 : ℕ) • z₀ = 0 := by
    calc
      (20 : ℕ) • z₀ = -(2 • (x₀ - 3 • x₁)) - 6 • (3 • y₀ - y₁) -
          2 • (-x₀ + 2 • y₀ - 2 • x₁ + y₁) - 8 • (-2 • y₀ - z₀ + 2 • x₁ + 2 • y₁) -
          6 • (-y₀ - 2 • z₀ - x₁ - 2 • y₁) := by abel
      _ = 0 := by simp only [hr0, hr1, hr2, hr3, hr5, smul_zero, neg_zero, sub_zero]
  have hx₁ : (20 : ℕ) • x₁ = 0 := by
    calc
      (20 : ℕ) • x₁ = -(3 • (x₀ - 3 • x₁)) + 3 • (3 • y₀ - y₁) -
          3 • (-x₀ + 2 • y₀ - 2 • x₁ + y₁) + 2 • (-2 • y₀ - z₀ + 2 • x₁ + 2 • y₁) -
          (-y₀ - 2 • z₀ - x₁ - 2 • y₁) := by abel
      _ = 0 := by simp only [hr0, hr1, hr2, hr3, hr5, smul_zero, neg_zero, add_zero, sub_zero]
  have hy₁ : (20 : ℕ) • y₁ = 0 := by
    calc
      (20 : ℕ) • y₁ = 3 • (x₀ - 3 • x₁) + (3 • y₀ - y₁) +
          3 • (-x₀ + 2 • y₀ - 2 • x₁ + y₁) + 6 • (-2 • y₀ - z₀ + 2 • x₁ + 2 • y₁) -
          3 • (-y₀ - 2 • z₀ - x₁ - 2 • y₁) := by abel
      _ = 0 := by simp only [hr0, hr1, hr2, hr3, hr5, smul_zero, add_zero, sub_zero]
  have hz₁ : (20 : ℕ) • z₁ = 0 := by
    calc
      (20 : ℕ) • z₁ = 30 • (x₀ - 3 • x₁) + 26 • (3 • y₀ - y₁) -
          10 • (-x₀ + 2 • y₀ - 2 • x₁ + y₁) + 12 • (-2 • y₀ - z₀ + 2 • x₁ + 2 • y₁) +
          20 • (-2 • x₀ - 2 • y₀ + 2 • x₁ + z₁) - 6 • (-y₀ - 2 • z₀ - x₁ - 2 • y₁) := by abel
      _ = 0 := by simp only [hr0, hr1, hr2, hr3, hr4, hr5, smul_zero, add_zero, sub_zero]
  have hc₀_zero : (20 : ℕ) • c₀ = 0 := by
    have hle : Subgroup.closure ({genT5, genL5, genM5} : Set (CongruenceSubgroup.Gamma1 5)) ≤
        ((20 : ℕ) • c₀).kerSubgroup := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact hx₀
      · exact hy₀
      · exact hz₀
    rw [gamma1_five_closure] at hle
    exact OneCocycle.ext fun g => hle (Subgroup.mem_top g)
  have hc₁_zero : (20 : ℕ) • c₁ = 0 := by
    have hle : Subgroup.closure ({genT5, genL5, genM5} : Set (CongruenceSubgroup.Gamma1 5)) ≤
        ((20 : ℕ) • c₁).kerSubgroup := by
      rw [Subgroup.closure_le]
      rintro g (rfl | rfl | rfl)
      · exact hx₁
      · exact hy₁
      · exact hz₁
    rw [gamma1_five_closure] at hle
    exact OneCocycle.ext fun g => hle (Subgroup.mem_top g)
  have hgen := sup_eq_top_of_subgroupAmalgam_surjective
    (gamma1_subgroupAmalgamToAmbient_bijective Nat.prime_three (by decide : Nat.Coprime 5 3)).2
  refine cocycle_eq_zero_of_res_sup_eq_top hgen ((20 : ℕ) • c) ?_ ?_
  · exact OneCocycle.ext fun ⟨_, ⟨g, rfl⟩⟩ => congrArg (fun d => d g) hc₀_zero
  · exact OneCocycle.ext fun ⟨_, ⟨g, rfl⟩⟩ => congrArg (fun d => d g) hc₁_zero

/-- Unconditional vanishing `H¹(Γ₁(3, ℤ[1/2]), 𝔽₅) = 0`. -/
theorem subsingleton_cohomologyH1_gamma1ZInv_three_two_mod5 :
    Subsingleton
      (CohomologyH1 (ZMod 5) ↥(Gamma1ZInv 3 2) (TrivialActionModule (ZMod 5))) := by
  refine ⟨fun z₁ z₂ => ?_⟩
  have hz :
      ∀ z : CohomologyH1 (ZMod 5) ↥(Gamma1ZInv 3 2) (TrivialActionModule (ZMod 5)), z = 0 := by
    intro z
    have h9 := nine_smul_cohomologyH1_gamma1ZInv_three_two_eq_zero z
    rw [← Nat.cast_smul_eq_nsmul (ZMod 5) 9 z] at h9
    have hunit : (4 : ZMod 5) * ((9 : ℕ) : ZMod 5) = 1 := by decide
    calc
      z = (1 : ZMod 5) • z := (one_smul _ z).symm
      _ = (4 : ZMod 5) • (((9 : ℕ) : ZMod 5) • z) := by rw [← mul_smul, hunit]
      _ = 0 := by rw [h9, smul_zero]
  rw [hz z₁, hz z₂]

/-- Unconditional vanishing `H¹(Γ₁(5, ℤ[1/3]), 𝔽₇) = 0`. -/
theorem subsingleton_cohomologyH1_gamma1ZInv_five_three_mod7 :
    Subsingleton
      (CohomologyH1 (ZMod 7) ↥(Gamma1ZInv 5 3) (TrivialActionModule (ZMod 7))) := by
  refine ⟨fun z₁ z₂ => ?_⟩
  have hz :
      ∀ z : CohomologyH1 (ZMod 7) ↥(Gamma1ZInv 5 3) (TrivialActionModule (ZMod 7)), z = 0 := by
    intro z
    have h20 := twenty_smul_cohomologyH1_gamma1ZInv_five_three_eq_zero z
    rw [← Nat.cast_smul_eq_nsmul (ZMod 7) 20 z] at h20
    have hunit : (6 : ZMod 7) * ((20 : ℕ) : ZMod 7) = 1 := by decide
    calc
      z = (1 : ZMod 7) • z := (one_smul _ z).symm
      _ = (6 : ZMod 7) • (((20 : ℕ) : ZMod 7) • z) := by rw [← mul_smul, hunit]
      _ = 0 := by rw [h20, smul_zero]
  rw [hz z₁, hz z₂]

end CongruencePresentations

/-! ### 2. Explicit Eisenstein Upper-Right Entry `1`-Cocycle on `Γ₁(N, ℤ[1/ℓ])` -/

section UpperRightCocycle

private theorem sl2ZInv_det {ℓ : ℕ} (g : SL(2, Localization.Away (ℓ : ℤ))) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.2
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2ZInv_mul_01 {ℓ : ℕ} (A B : SL(2, Localization.Away (ℓ : ℤ))) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  change (A.1 * B.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

/-- Canonical parabolic element `T = [[1, 1], [0, 1]]` inside `Γ₁(N)` for every `N : ℕ`. -/
def modularTInGamma1 (N : ℕ) : CongruenceSubgroup.Gamma1 N :=
  ⟨ModularGroup.T, by
    rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
    simp⟩

@[simp]
theorem coe_modularTInGamma1 (N : ℕ) : (modularTInGamma1 N : SL(2, ℤ)) = ModularGroup.T :=
  rfl

/-- **Explicit Eisenstein Upper-Right Entry `1`-Cocycle on `Γ₁(N, ℤ[1/ℓ])`**:
for `gcd(N, ℓ) = 1`, sends `γ ∈ Γ₁(N, ℤ[1/ℓ])` to `zInvToZMod N ℓ hcop (γ.1 0 1) ∈ ZMod N`. -/
noncomputable def gamma1ZInvUpperRightCocycle (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    OneCocycle (ZMod N) ↥(Gamma1ZInv N ℓ) (TrivialActionModule (ZMod N)) where
  toFun γ := ⟨zInvToZMod N ℓ hcop (γ.1 0 1)⟩
  map_mul_cocycle' γ δ := by
    obtain ⟨hγ10, hγ11⟩ := (mem_gamma1ZInv_iff_zInvToZMod hcop).mp γ.2
    obtain ⟨_, hδ11⟩ := (mem_gamma1ZInv_iff_zInvToZMod hcop).mp δ.2
    have hγ00 : zInvToZMod N ℓ hcop (γ.1 0 0) = 1 := by
      have hdet := congrArg (zInvToZMod N ℓ hcop) (sl2ZInv_det γ.1)
      rw [map_sub, map_mul, map_mul, map_one, hγ11, hγ10, mul_one, mul_zero, sub_zero] at hdet
      exact hdet
    apply TrivialActionModule.ext
    change zInvToZMod N ℓ hcop ((γ.1 * δ.1) 0 1) =
      zInvToZMod N ℓ hcop (γ.1 0 1) + zInvToZMod N ℓ hcop (δ.1 0 1)
    rw [sl2ZInv_mul_01, map_add, map_mul, map_mul, hγ00, hδ11, one_mul, mul_one, add_comm]

@[simp]
theorem gamma1ZInvUpperRightCocycle_apply_val (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    (γ : ↥(Gamma1ZInv N ℓ)) :
    (gamma1ZInvUpperRightCocycle N ℓ hcop γ).val = zInvToZMod N ℓ hcop (γ.1 0 1) :=
  rfl

/-- Restricted to `Γ₁(N)`, `gamma1ZInvUpperRightCocycle N ℓ hcop` maps `T` to `1 ∈ ZMod N`. -/
theorem res_gamma1StdEmb_upperRightCocycle_apply_T (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    (resCocycle (gamma1StdEmb N ℓ) (gamma1ZInvUpperRightCocycle N ℓ hcop)
      (modularTInGamma1 N)).val = 1 := by
  rw [resCocycle_apply, gamma1ZInvUpperRightCocycle_apply_val]
  change zInvToZMod N ℓ hcop (sl2StdEmb ℓ ModularGroup.T 0 1) = 1
  have hT01 : ModularGroup.T 0 1 = 1 := rfl
  rw [sl2StdEmb_apply, hT01, zInvToZMod_algebraMap, Int.cast_one]

/-- For `1 < N` and `gcd(N, ℓ) = 1`, the restriction of `[gamma1ZInvUpperRightCocycle N ℓ hcop]`
to `H¹(Γ₁(N), ℤ/Nℤ)` is nonzero. -/
theorem mkH1_res_upperRightCocycle_ne_zero {N ℓ : ℕ} (hN : 1 < N) (hcop : Nat.Coprime N ℓ) :
    resH1 (gamma1StdEmb N ℓ) (mkH1 (gamma1ZInvUpperRightCocycle N ℓ hcop)) ≠ 0 := by
  intro hzero
  rw [resH1_mkH1, mkH1_eq_zero_iff,
    oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul, Submodule.mem_bot] at hzero
  have hval := congrArg (fun d => (d (modularTInGamma1 N)).val) hzero
  rw [res_gamma1StdEmb_upperRightCocycle_apply_T, OneCocycle.zero_apply,
    TrivialActionModule.zero_val] at hval
  have h10 : ((1 : ℕ) : ZMod N) = 0 := by simpa using hval
  have hdvd : N ∣ 1 := (ZMod.natCast_eq_zero_iff 1 N).mp h10
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hN hdvd

/-- Concrete producer 1 for `gamma1ZInvUpperRightCocycle` and `modularTInGamma1` at `(N, ℓ) =
(5, 2)`. -/
theorem mkH1_upperRightCocycle_five_two_ne_zero :
    (resCocycle (gamma1StdEmb 5 2) (gamma1ZInvUpperRightCocycle 5 2 (by decide))
        (modularTInGamma1 5)).val = 1 ∧
      mkH1 (gamma1ZInvUpperRightCocycle 5 2 (by decide)) ≠ 0 ∧
      resH1 (gamma1StdEmb 5 2) (mkH1 (gamma1ZInvUpperRightCocycle 5 2 (by decide))) ≠ 0 := by
  have hres := mkH1_res_upperRightCocycle_ne_zero (by decide : 1 < 5) (by decide : Nat.Coprime 5 2)
  refine ⟨res_gamma1StdEmb_upperRightCocycle_apply_T 5 2 (by decide), fun h0 => hres ?_, hres⟩
  rw [h0, map_zero]

/-- Concrete producer 2 for `gamma1ZInvUpperRightCocycle` and `modularTInGamma1` at `(N, ℓ) =
(7, 3)`. -/
theorem mkH1_upperRightCocycle_seven_three_ne_zero :
    (resCocycle (gamma1StdEmb 7 3) (gamma1ZInvUpperRightCocycle 7 3 (by decide))
        (modularTInGamma1 7)).val = 1 ∧
      mkH1 (gamma1ZInvUpperRightCocycle 7 3 (by decide)) ≠ 0 ∧
      resH1 (gamma1StdEmb 7 3) (mkH1 (gamma1ZInvUpperRightCocycle 7 3 (by decide))) ≠ 0 := by
  have hres := mkH1_res_upperRightCocycle_ne_zero (by decide : 1 < 7) (by decide : Nat.Coprime 7 3)
  refine ⟨res_gamma1StdEmb_upperRightCocycle_apply_T 7 3 (by decide), fun h0 => hres ?_, hres⟩
  rw [h0, map_zero]

end UpperRightCocycle

/-! ### 3. `p`-Adic Torsion-Cocycle Lifts and Orthogonal-Sum Pairings -/

section PadicCocycleAndPairing

/-- Characterization of zero in `QuotSMulTop r M`. -/
theorem mk_quotSMulTop_zero_iff {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (r : R) (x : M) :
    (Submodule.Quotient.mk x : QuotSMulTop r M) = 0 ↔ ∃ y : M, r • y = x := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
  simp

/-- Trivial localization at `Submonoid.powers (1 : R)` via `LinearMap.id`. -/
theorem isLocalizedModule_powers_one_id (R M : Type*) [CommRing R] [AddCommGroup M]
    [Module R M] :
    IsLocalizedModule (Submonoid.powers (1 : R)) (LinearMap.id : M →ₗ[R] M) where
  map_units := by
    rintro ⟨s, ⟨n, rfl⟩⟩
    dsimp only
    rw [one_pow, map_one]
    exact isUnit_one
  surj y := ⟨(y, ⟨1, Submonoid.one_mem _⟩), by simp⟩
  exists_of_eq h := ⟨⟨1, Submonoid.one_mem _⟩, by simpa using h⟩

/-- Canonical additive homomorphism `ZMod p →+ QuotSMulTop (p : ℤ_[p]) ℤ_[p]` sending `x` to the
mod-`p` residue class of `(x.val : ℤ_[p])`. -/
noncomputable def zmodToQuotPadic (p : ℕ) [Fact (Nat.Prime p)] :
    ZMod p →+ QuotSMulTop (p : ℤ_[p]) ℤ_[p] where
  toFun x := Submodule.Quotient.mk (x.val : ℤ_[p])
  map_zero' := by
    rw [ZMod.val_zero, Nat.cast_zero, Submodule.Quotient.mk_zero]
  map_add' x y := by
    have hdiv : p * ((x.val + y.val) / p) + (x.val + y.val) % p = x.val + y.val :=
      Nat.div_add_mod (x.val + y.val) p
    have hrem : (x + y).val = (x.val + y.val) % p := ZMod.val_add x y
    rw [← hrem] at hdiv
    have hcast :
        ((x.val : ℤ_[p]) + (y.val : ℤ_[p])) - ((x + y).val : ℤ_[p]) =
          (p : ℤ_[p]) • (((x.val + y.val) / p : ℕ) : ℤ_[p]) := by
      have hnat := congrArg (Nat.cast (R := ℤ_[p])) hdiv
      simp only [Nat.cast_add, Nat.cast_mul, smul_eq_mul] at hnat ⊢
      linear_combination -hnat
    symm
    rw [← Submodule.Quotient.mk_add, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
      mk_quotSMulTop_zero_iff]
    exact ⟨(((x.val + y.val) / p : ℕ) : ℤ_[p]), hcast.symm⟩

@[simp]
theorem zmodToQuotPadic_apply (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) :
    zmodToQuotPadic p x = Submodule.Quotient.mk (x.val : ℤ_[p]) :=
  rfl

/-- Lifts a trivial-action `ZMod p`-valued `1`-cocycle on `G` to a `ℤ_[p]`-linear `1`-cocycle
valued in `QuotSMulTop (p : ℤ_[p]) ℤ_[p]`. -/
noncomputable def padicLiftCocycle (p : ℕ) [Fact (Nat.Prime p)] {G : Type*} [Group G]
    (c : OneCocycle (ZMod p) G (TrivialActionModule (ZMod p))) :
    OneCocycle ℤ_[p] G (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])) where
  toFun g := ⟨zmodToQuotPadic p (c g).val⟩
  map_mul_cocycle' g h := by
    apply TrivialActionModule.ext
    have hmul := congrArg TrivialActionModule.val (c.map_mul_cocycle g h)
    change zmodToQuotPadic p (c (g * h)).val =
      zmodToQuotPadic p (c g).val + zmodToQuotPadic p (c h).val
    rw [hmul, TrivialActionModule.add_val, TrivialActionModule.trivial_smul, map_add]

@[simp]
theorem padicLiftCocycle_apply_val (p : ℕ) [Fact (Nat.Prime p)] {G : Type*} [Group G]
    (c : OneCocycle (ZMod p) G (TrivialActionModule (ZMod p))) (g : G) :
    (padicLiftCocycle p c g).val = zmodToQuotPadic p (c g).val :=
  rfl

/-- Embeds the mod-`p` rank-`2` oldspace quotient `QuotSMulTop (p : ℤ_[p]) (ℤ_[p] × ℤ_[p])` into
`H¹(Γ₁(N), ℤ_[p]/pℤ_[p])²` via `(a, b) ↦ (a • [c₀], b • [c₀])`. -/
noncomputable def padicEmbedOld (p N : ℕ) [Fact (Nat.Prime p)]
    (c₀ : OneCocycle ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N)
      (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p]))) :
    QuotSMulTop (p : ℤ_[p]) (ℤ_[p] × ℤ_[p]) →ₗ[ℤ_[p]]
      CohomologyH1 ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N)
        (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])) ×
      CohomologyH1 ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N)
        (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])) :=
  Submodule.liftQ ((p : ℤ_[p]) • (⊤ : Submodule ℤ_[p] (ℤ_[p] × ℤ_[p])))
    ((LinearMap.toSpanSingleton ℤ_[p] _ (mkH1 c₀)).prodMap
      (LinearMap.toSpanSingleton ℤ_[p] _ (mkH1 c₀)))
    (by
      let ϖ : ℤ_[p] := (p : ℤ_[p])
      have hp_smul_z₀ : ϖ • mkH1 c₀ = 0 := by
        rw [← map_smul]
        suffices hp_c : ϖ • c₀ = 0 by rw [hp_c, map_zero]
        refine OneCocycle.ext fun g => TrivialActionModule.ext ?_
        obtain ⟨u, hu⟩ := Submodule.Quotient.mk_surjective _ (c₀ g).val
        change ϖ • (c₀ g).val = 0
        rw [← hu]
        change Submodule.Quotient.mk (ϖ • u) = 0
        exact (mk_quotSMulTop_zero_iff ϖ (ϖ • u)).mpr ⟨u, rfl⟩
      intro x hx
      rw [Submodule.mem_smul_pointwise_iff_exists] at hx
      rcases hx with ⟨y, _, rfl⟩
      rw [LinearMap.mem_ker, map_smul]
      refine Prod.ext ?_ ?_
      · change (p : ℤ_[p]) • (y.1 • mkH1 c₀) = 0
        rw [smul_comm, hp_smul_z₀, smul_zero]
      · change (p : ℤ_[p]) • (y.2 • mkH1 c₀) = 0
        rw [smul_comm, hp_smul_z₀, smul_zero])

@[simp]
theorem padicEmbedOld_apply_mk (p N : ℕ) [Fact (Nat.Prime p)]
    (c₀ : OneCocycle ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N)
      (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])))
    (ab : ℤ_[p] × ℤ_[p]) :
    padicEmbedOld p N c₀ (Submodule.Quotient.mk ab) = (ab.1 • mkH1 c₀, ab.2 • mkH1 c₀) :=
  rfl

/-- Whenever `c₀ (modularTInGamma1 N)` equals `1 mod p`, `padicEmbedOld p N c₀` is injective. -/
theorem padicEmbedOld_injective (p N : ℕ) [Fact (Nat.Prime p)]
    (c₀ : OneCocycle ℤ_[p] ↥(CongruenceSubgroup.Gamma1 N)
      (TrivialActionModule (QuotSMulTop (p : ℤ_[p]) ℤ_[p])))
    (hc₀_T : (c₀ (modularTInGamma1 N)).val = Submodule.Quotient.mk (1 : ℤ_[p])) :
    Function.Injective (padicEmbedOld p N c₀) := by
  let ϖ : ℤ_[p] := (p : ℤ_[p])
  intro q₁ q₂ hq
  obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
  obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
  have hsub : padicEmbedOld p N c₀ (Submodule.Quotient.mk ((a₁, b₁) - (a₂, b₂))) = 0 := by
    rw [Submodule.Quotient.mk_sub, map_sub, hq, sub_self]
  rw [padicEmbedOld_apply_mk] at hsub
  have hcoord :
      ∀ r : ℤ_[p], r • mkH1 c₀ = 0 → ∃ u : ℤ_[p], ϖ • u = r := by
    intro r hr
    rw [← map_smul, mkH1_eq_zero_iff,
      oneCoboundary_eq_bot_of_trivial TrivialActionModule.trivial_smul, Submodule.mem_bot] at hr
    have hT := congrArg (fun d => (d (modularTInGamma1 N)).val) hr
    change r • (c₀ (modularTInGamma1 N)).val = 0 at hT
    rw [hc₀_T] at hT
    change (Submodule.Quotient.mk (r * 1) : QuotSMulTop ϖ ℤ_[p]) = 0 at hT
    rw [mul_one, mk_quotSMulTop_zero_iff] at hT
    exact hT
  obtain ⟨u₁, hu₁⟩ := hcoord (a₁ - a₂) (congrArg Prod.fst hsub)
  obtain ⟨u₂, hu₂⟩ := hcoord (b₁ - b₂) (congrArg Prod.snd hsub)
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, mk_quotSMulTop_zero_iff]
  exact ⟨(u₁, u₂), Prod.ext hu₁ hu₂⟩

/-- Producer 1 for `zmodToQuotPadic`, `padicLiftCocycle`, and `padicEmbedOld` at `(p, N) =
(2, 3)`. -/
theorem padicEmbedOld_injective_two_three :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    zmodToQuotPadic 2 1 ≠ 0 ∧
      Function.Injective
        (padicEmbedOld 2 3
          (padicLiftCocycle 2 (resCocycle (CongruenceSubgroup.Gamma1 3).subtype
            sl2ModTwoCocycle))) := by
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h10 : zmodToQuotPadic 2 1 ≠ 0 := by
    intro h0
    rw [zmodToQuotPadic_apply, ZMod.val_one, Nat.cast_one, mk_quotSMulTop_zero_iff] at h0
    obtain ⟨y, hy⟩ := h0
    exact (PadicInt.irreducible_p (p := 2)).not_isUnit (isUnit_of_dvd_one ⟨y, hy.symm⟩)
  refine ⟨h10, padicEmbedOld_injective 2 3 _ ?_⟩
  rw [padicLiftCocycle_apply_val, resCocycle_apply, Subgroup.coe_subtype, coe_modularTInGamma1,
    sl2ModTwoCocycle_apply_T, zmodToQuotPadic_apply, ZMod.val_one, Nat.cast_one]

/-- Producer 2 for `zmodToQuotPadic`, `padicLiftCocycle`, and `padicEmbedOld` at `(p, N) =
(3, 5)`. -/
theorem padicEmbedOld_injective_three_five :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    zmodToQuotPadic 3 1 ≠ 0 ∧
      Function.Injective
        (padicEmbedOld 3 5
          (padicLiftCocycle 3 (resCocycle (CongruenceSubgroup.Gamma1 5).subtype
            sl2ModThreeCocycle))) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have h10 : zmodToQuotPadic 3 1 ≠ 0 := by
    intro h0
    rw [zmodToQuotPadic_apply, ZMod.val_one, Nat.cast_one, mk_quotSMulTop_zero_iff] at h0
    obtain ⟨y, hy⟩ := h0
    exact (PadicInt.irreducible_p (p := 3)).not_isUnit (isUnit_of_dvd_one ⟨y, hy.symm⟩)
  refine ⟨h10, padicEmbedOld_injective 3 5 _ ?_⟩
  rw [padicLiftCocycle_apply_val, resCocycle_apply, Subgroup.coe_subtype, coe_modularTInGamma1,
    sl2ModThreeCocycle_apply_T, zmodToQuotPadic_apply, ZMod.val_one, Nat.cast_one]

/-- Orthogonal direct-sum `R`-bilinear pairing `(x, y) ↦ B x.1 y.1 + B x.2 y.2` on `M × M`. -/
noncomputable def orthSumLinearPairing {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (B : M →ₗ[R] M →ₗ[R] R) : (M × M) →ₗ[R] (M × M) →ₗ[R] R :=
  LinearMap.mk₂ R (fun x y : M × M => B x.1 y.1 + B x.2 y.2)
    (fun x₁ x₂ y => by
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      abel)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ => by
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      abel)
    (fun r x y => by
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul]
      ring)

@[simp]
theorem orthSumLinearPairing_apply {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] R) (x y : M × M) :
    orthSumLinearPairing B x y = B x.1 y.1 + B x.2 y.2 :=
  rfl

/-- Perfectness (`Function.Bijective`) of `orthSumLinearPairing B` when `B` is perfect. -/
theorem bijective_orthSumLinearPairing {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {B : M →ₗ[R] M →ₗ[R] R} (hB : Function.Bijective B) :
    Function.Bijective (orthSumLinearPairing B) := by
  constructor
  · intro x y hxy
    have h1 : B x.1 = B y.1 := LinearMap.ext fun z => by
      simpa only [orthSumLinearPairing_apply, map_zero, add_zero] using
        LinearMap.congr_fun hxy (z, 0)
    have h2 : B x.2 = B y.2 := LinearMap.ext fun z => by
      simpa only [orthSumLinearPairing_apply, map_zero, zero_add] using
        LinearMap.congr_fun hxy (0, z)
    exact Prod.ext (hB.injective h1) (hB.injective h2)
  · intro φ
    obtain ⟨x₁, hx₁⟩ := hB.surjective (φ.comp (LinearMap.inl R M M))
    obtain ⟨x₂, hx₂⟩ := hB.surjective (φ.comp (LinearMap.inr R M M))
    refine ⟨(x₁, x₂), LinearMap.ext ?_⟩
    rintro ⟨z₁, z₂⟩
    have hz : (z₁, z₂) = LinearMap.inl R M M z₁ + LinearMap.inr R M M z₂ :=
      Prod.ext (add_zero z₁).symm (zero_add z₂).symm
    conv_rhs => rw [hz, map_add]
    rw [orthSumLinearPairing_apply, LinearMap.congr_fun hx₁ z₁, LinearMap.congr_fun hx₂ z₂]
    rfl

/-- Producer 1 for `orthSumLinearPairing` on `ℤ × ℤ`. -/
theorem bijective_orthSumLinearPairing_int :
    Function.Bijective (orthSumLinearPairing (LinearMap.mul ℤ ℤ)) := by
  refine bijective_orthSumLinearPairing ⟨?_, ?_⟩
  · intro a b hab
    simpa using LinearMap.congr_fun hab 1
  · intro f
    refine ⟨f 1, LinearMap.ext fun z => ?_⟩
    simpa [mul_comm] using (f.map_smul z 1).symm

/-- Producer 2 for `orthSumLinearPairing` on `ZMod 5 × ZMod 5`. -/
theorem bijective_orthSumLinearPairing_zmod5 :
    Function.Bijective (orthSumLinearPairing (LinearMap.mul (ZMod 5) (ZMod 5))) := by
  refine bijective_orthSumLinearPairing ⟨?_, ?_⟩
  · intro a b hab
    simpa using LinearMap.congr_fun hab 1
  · intro f
    refine ⟨f 1, LinearMap.ext fun z => ?_⟩
    simpa [mul_comm] using (f.map_smul z 1).symm

end PadicCocycleAndPairing

end ModularityLifting.IharaCongruence.EisensteinSharpness
