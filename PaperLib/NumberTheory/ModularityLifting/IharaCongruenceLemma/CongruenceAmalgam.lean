module

public import PaperLib.NumberTheory.ModularityLifting.IharaCongruenceLemma.TreeAmalgam

/-!
# Level-$N$ Congruence Subgroup Amalgam Decomposition $\Gamma_1(N, \mathbb{Z}[1/\ell])$

Building on `ModularityLifting.IharaCongruence.TreeAmalgam`, this module proves, under standard
Lean axioms, the level-$N$ congruence subgroup generalization of the Serre–Ihara amalgamated free
product decomposition:
\[
  \Gamma_1(N) *_{\Gamma_1(N) \cap \Gamma_0(\ell)} \Gamma_1(N)
  \xrightarrow{\sim} \Gamma_1(N, \mathbb{Z}[1/\ell])
\]
for every prime $\ell$ coprime to $N$, together with transitive coset factorizations
$\mathrm{SL}_2(\mathbb{Z}) = \Gamma_1(N)\Gamma_0(\ell) = \Gamma_1(N)\Gamma^0(\ell)$, concrete
arithmetic witnesses at $(N, \ell) = (3, 2)$ and $(N, \ell) = (5, 3)$, and the exact coprimality
sharpness criterion showing that $\gcd(N, \ell) = 1$ is strictly necessary for the second
degeneracy map on $\Gamma_1(N)$.

## Main declarations

- **Mod-$N$ reduction and level-$N$ congruence subgroup**:
  `zInvToZMod`, `zInvToZMod_algebraMap`, `Gamma1ZInv`, `mem_gamma1ZInv_iff`,
  `mem_gamma1ZInv_iff_zInvToZMod`.
- **Level-$N$ degeneracy maps and amalgam diagram**:
  `gamma0SwapHom_mem_gamma1`, `gamma1InfIncl`, `gamma1SwapHom`, `gamma1StdEmb`, `gamma1ConjEmb`,
  `gamma1AmalgamDiagram`, `amalgamToGamma1ZInv`, `amalgamToGamma1ZInv_of_false`,
  `amalgamToGamma1ZInv_of_true`, `amalgamToGamma1ZInv_base`.
- **CRT coset factorizations and Main Theorem**:
  `exists_gamma1_mul_gamma0`, `exists_gamma1_mul_gammaUpper0`,
  `amalgamToGamma1ZInv_injective`, `amalgamToGamma1ZInv_surjective`,
  `amalgamToGamma1ZInv_bijective`, `gamma1ZInvEquivAmalgam`.
- **Concrete witnesses and sharpness of $\gcd(N, \ell) = 1$**:
  `zInvToZMod_three_two_invSelf`, `zInvToZMod_five_three_invSelf`,
  `conjUpper_mem_gamma1ZInv_three_two`, `conjUpper_mem_gamma1ZInv_five_three`,
  `modularS_mem_gamma1_three_mul_gamma0_two`, `modularS_mem_gamma1_five_mul_gamma0_three`,
  `gamma1ZInv_equiv_amalgam_three_two`, `gamma1ZInv_equiv_amalgam_five_three`,
  `gamma0SwapHom_not_mem_gamma1_two`, `gamma0SwapHom_not_mem_gamma1_three`,
  `forall_gamma0SwapHom_mem_gamma1_iff_coprime`.

## References

- J.-P. Serre (1980), *Trees*, Springer Monographs in Mathematics, Chapter II, Section 1.4,
  Corollary 1.
- Y. Ihara (1966), *On discrete subgroups of the two by two projective linear group over
  $p$-adic fields*, J. Math. Soc. Japan 18, 219–235.
- K. A. Ribet (1990), *On modular representations of
  $\mathrm{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$ arising from modular forms*,
  Invent. Math. 100, 431–476, Section 3.
-/

@[expose] public section

open scoped MatrixGroups
open ModularityLifting.IharaCongruence.TreeAmalgam

namespace ModularityLifting.IharaCongruence.CongruenceAmalgam

/-! ### 1. Matrix Helpers, Mod-$N$ Reduction, and $\Gamma_1(N, \mathbb{Z}[1/\ell])$ -/

private theorem sl2_ext {R : Type*} [CommRing R] {A B : SL(2, R)}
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

private def mkSL2 {R : Type*} [CommRing R] (a b c d : R) (hdet : a * d - b * c = 1) : SL(2, R) :=
  ⟨Matrix.of ![![a, b], ![c, d]], by
    rw [Matrix.det_fin_two_of]
    exact hdet⟩

@[simp] private theorem mkSL2_00 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 0 0 = a := rfl

@[simp] private theorem mkSL2_01 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 0 1 = b := rfl

@[simp] private theorem mkSL2_10 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 1 0 = c := rfl

@[simp] private theorem mkSL2_11 {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    mkSL2 a b c d h 1 1 = d := rfl

private theorem sl2_mul_00 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 0 0 = A 0 0 * B 0 0 + A 0 1 * B 1 0 := by
  change (A.1 * B.1) 0 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_mul_01 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  change (A.1 * B.1) 0 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_mul_10 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 1 0 = A 1 0 * B 0 0 + A 1 1 * B 1 0 := by
  change (A.1 * B.1) 1 0 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_mul_11 {R : Type*} [CommRing R] (A B : SL(2, R)) :
    (A * B) 1 1 = A 1 0 * B 0 1 + A 1 1 * B 1 1 := by
  change (A.1 * B.1) 1 1 = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

private theorem sl2_det_expl {R : Type*} [CommRing R] (A : SL(2, R)) :
    A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private theorem sl2_one_00 {R : Type*} [CommRing R] : (1 : SL(2, R)) 0 0 = 1 := rfl

private theorem sl2_one_01 {R : Type*} [CommRing R] : (1 : SL(2, R)) 0 1 = 0 := rfl

private theorem sl2_one_10 {R : Type*} [CommRing R] : (1 : SL(2, R)) 1 0 = 0 := rfl

private theorem sl2_one_11 {R : Type*} [CommRing R] : (1 : SL(2, R)) 1 1 = 1 := rfl

private theorem sl2_inv_eq_mkSL2 {R : Type*} [CommRing R] (A : SL(2, R)) :
    A⁻¹ = mkSL2 (A 1 1) (-A 0 1) (-A 1 0) (A 0 0) (by
      calc
        A 1 1 * A 0 0 - -A 0 1 * -A 1 0 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := by ring
        _ = 1 := sl2_det_expl A) := by
  apply mul_left_cancel (a := A)
  rw [mul_inv_cancel]
  apply sl2_ext
  · rw [sl2_mul_00, mkSL2_00, mkSL2_10, sl2_one_00]
    calc
      1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := (sl2_det_expl A).symm
      _ = A 0 0 * A 1 1 + A 0 1 * -A 1 0 := by ring
  · rw [sl2_mul_01, mkSL2_01, mkSL2_11, sl2_one_01]
    ring
  · rw [sl2_mul_10, mkSL2_00, mkSL2_10, sl2_one_10]
    ring
  · rw [sl2_mul_11, mkSL2_01, mkSL2_11, sl2_one_11]
    calc
      1 = A 0 0 * A 1 1 - A 0 1 * A 1 0 := (sl2_det_expl A).symm
      _ = A 1 0 * -A 0 1 + A 1 1 * A 0 0 := by ring

private theorem mkSL2_mul {R : Type*} [CommRing R] (a₁ b₁ c₁ d₁ : R) (h₁ : a₁ * d₁ - b₁ * c₁ = 1)
    (a₂ b₂ c₂ d₂ : R) (h₂ : a₂ * d₂ - b₂ * c₂ = 1) :
    mkSL2 a₁ b₁ c₁ d₁ h₁ * mkSL2 a₂ b₂ c₂ d₂ h₂ =
      mkSL2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂) (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) (by
        calc
          (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) - (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂)
              = (a₁ * d₁ - b₁ * c₁) * (a₂ * d₂ - b₂ * c₂) := by ring
          _ = 1 := by rw [h₁, h₂, mul_one]) :=
  sl2_ext (sl2_mul_00 _ _) (sl2_mul_01 _ _) (sl2_mul_10 _ _) (sl2_mul_11 _ _)

private theorem mkSL2_inv {R : Type*} [CommRing R] (a b c d : R) (h : a * d - b * c = 1) :
    (mkSL2 a b c d h)⁻¹ = mkSL2 d (-b) (-c) a (by
      calc
        d * a - -b * -c = a * d - b * c := by ring
        _ = 1 := h) := by
  rw [sl2_inv_eq_mkSL2]
  rfl

private def upperElem (x : ℤ) : SL(2, ℤ) := mkSL2 1 x 0 1 (by ring)

private def lowerElem (x : ℤ) : SL(2, ℤ) := mkSL2 1 0 x 1 (by ring)

/-- Canonical reduction ring homomorphism $\mathbb{Z}[1/\ell] \to \mathbb{Z}/N\mathbb{Z}$ when
$\gcd(N, \ell) = 1$, sending $\ell^{-1}$ to the modular inverse of $\ell$ mod $N$. -/
noncomputable def zInvToZMod (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    Localization.Away (ℓ : ℤ) →+* ZMod N :=
  IsLocalization.Away.lift (ℓ : ℤ) (g := Int.castRingHom (ZMod N)) (by
    change IsUnit (((ℓ : ℤ) : ZMod N))
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop.symm)

theorem zInvToZMod_algebraMap (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) (m : ℤ) :
    zInvToZMod N ℓ hcop (algebraMap ℤ (Localization.Away (ℓ : ℤ)) m) = (m : ZMod N) :=
  IsLocalization.Away.lift_eq (ℓ : ℤ) _ m

private theorem zInvToZMod_eq_zero_iff_dvd {N ℓ : ℕ} (hcop : Nat.Coprime N ℓ)
    (x : Localization.Away (ℓ : ℤ)) :
    zInvToZMod N ℓ hcop x = 0 ↔ (N : Localization.Away (ℓ : ℤ)) ∣ x := by
  constructor
  · intro hx
    obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (ℓ : ℤ) x
    have hmod := congr_arg (zInvToZMod N ℓ hcop) ha
    rw [map_mul, map_pow, hx, zero_mul, zInvToZMod_algebraMap] at hmod
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd a N).mp hmod.symm
    have hmul :
        algebraMap ℤ (Localization.Away (ℓ : ℤ)) (ℓ : ℤ) *
          IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ) = 1 :=
      IsLocalization.Away.mul_invSelf (ℓ : ℤ)
    refine ⟨algebraMap ℤ _ q *
      (IsLocalization.Away.invSelf (S := Localization.Away (ℓ : ℤ)) (ℓ : ℤ)) ^ k, ?_⟩
    calc
      x = x * (algebraMap ℤ _ (ℓ : ℤ) * IsLocalization.Away.invSelf (ℓ : ℤ)) ^ k := by
            rw [hmul, one_pow, mul_one]
      _ = (x * algebraMap ℤ _ (ℓ : ℤ) ^ k) * (IsLocalization.Away.invSelf (ℓ : ℤ)) ^ k := by ring
      _ = (N : Localization.Away (ℓ : ℤ)) *
            (algebraMap ℤ _ q * (IsLocalization.Away.invSelf (ℓ : ℤ)) ^ k) := by
            rw [ha, hq, map_mul, map_natCast, mul_assoc]
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_natCast, ZMod.natCast_self, zero_mul]

/-- The level-$N$ congruence subgroup $\Gamma_1(N, \mathbb{Z}[1/\ell]) \le
\mathrm{SL}_2(\mathbb{Z}[1/\ell])$ consisting of matrices congruent to
$\begin{pmatrix} 1 & * \\ 0 & 1 \end{pmatrix}$ modulo $N\mathbb{Z}[1/\ell]$. -/
def Gamma1ZInv (N ℓ : ℕ) : Subgroup SL(2, Localization.Away (ℓ : ℤ)) where
  carrier := { g |
    (N : Localization.Away (ℓ : ℤ)) ∣ (g 0 0 - 1) ∧
    (N : Localization.Away (ℓ : ℤ)) ∣ (g 1 1 - 1) ∧
    (N : Localization.Away (ℓ : ℤ)) ∣ g 1 0 }
  one_mem' := by simp [sl2_one_00, sl2_one_11, sl2_one_10]
  mul_mem' {a} {b} ha hb := by
    obtain ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩, ⟨w₁, hw₁⟩⟩ := ha
    obtain ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩, ⟨w₂, hw₂⟩⟩ := hb
    have ha00 : a 0 0 = 1 + (N : _) * u₁ := eq_add_of_sub_eq' hu₁
    have ha11 : a 1 1 = 1 + (N : _) * v₁ := eq_add_of_sub_eq' hv₁
    have hb00 : b 0 0 = 1 + (N : _) * u₂ := eq_add_of_sub_eq' hu₂
    have hb11 : b 1 1 = 1 + (N : _) * v₂ := eq_add_of_sub_eq' hv₂
    refine ⟨⟨u₁ + u₂ + (N : _) * u₁ * u₂ + a 0 1 * w₂, ?_⟩,
      ⟨w₁ * b 0 1 + v₁ + v₂ + (N : _) * v₁ * v₂, ?_⟩,
      ⟨w₁ * b 0 0 + a 1 1 * w₂, ?_⟩⟩
    · change (a * b) 0 0 - 1 = _
      rw [sl2_mul_00, ha00, hb00, hw₂]
      ring
    · change (a * b) 1 1 - 1 = _
      rw [sl2_mul_11, ha11, hb11, hw₁]
      ring
    · change (a * b) 1 0 = _
      rw [sl2_mul_10, hw₁, hw₂]
      ring
  inv_mem' {a} ha := by
    change (N : Localization.Away (ℓ : ℤ)) ∣ (a⁻¹ 0 0 - 1) ∧
      (N : Localization.Away (ℓ : ℤ)) ∣ (a⁻¹ 1 1 - 1) ∧
      (N : Localization.Away (ℓ : ℤ)) ∣ a⁻¹ 1 0
    rw [sl2_inv_eq_mkSL2]
    exact ⟨ha.2.1, ha.1, ha.2.2.neg_right⟩

@[simp] theorem mem_gamma1ZInv_iff {N ℓ : ℕ} {g : SL(2, Localization.Away (ℓ : ℤ))} :
    g ∈ Gamma1ZInv N ℓ ↔
      (N : Localization.Away (ℓ : ℤ)) ∣ (g 0 0 - 1) ∧
      (N : Localization.Away (ℓ : ℤ)) ∣ (g 1 1 - 1) ∧
      (N : Localization.Away (ℓ : ℤ)) ∣ g 1 0 := Iff.rfl

/-- Bottom-row modulo-$N$ characterization of `Gamma1ZInv N ℓ` when $\gcd(N, \ell) = 1$. -/
theorem mem_gamma1ZInv_iff_zInvToZMod {N ℓ : ℕ} (hcop : Nat.Coprime N ℓ)
    {g : SL(2, Localization.Away (ℓ : ℤ))} :
    g ∈ Gamma1ZInv N ℓ ↔
      zInvToZMod N ℓ hcop (g 1 0) = 0 ∧ zInvToZMod N ℓ hcop (g 1 1) = 1 := by
  rw [mem_gamma1ZInv_iff, ← zInvToZMod_eq_zero_iff_dvd hcop,
    ← zInvToZMod_eq_zero_iff_dvd hcop, ← zInvToZMod_eq_zero_iff_dvd hcop,
    map_sub, map_one, sub_eq_zero, map_sub, map_one, sub_eq_zero]
  constructor
  · rintro ⟨_, h11, h10⟩
    exact ⟨h10, h11⟩
  · rintro ⟨h10, h11⟩
    refine ⟨?_, h11, h10⟩
    have hdet := congr_arg (zInvToZMod N ℓ hcop) (sl2_det_expl g)
    rw [map_sub, map_mul, map_mul, map_one, h11, h10, mul_one, mul_zero, sub_zero] at hdet
    exact hdet

/-! ### 2. Level-$N$ Degeneracy Maps, CRT Coset Factorizations, and Main Theorem -/

/-- When $\gcd(N, \ell) = 1$, the level-swap map `gamma0SwapHom ℓ` preserves $\Gamma_1(N)$. -/
theorem gamma0SwapHom_mem_gamma1 {N ℓ : ℕ} (hcop : Nat.Coprime N ℓ) {g : SL(2, ℤ)}
    (hg1 : g ∈ CongruenceSubgroup.Gamma1 N) (hg0 : g ∈ CongruenceSubgroup.Gamma0 ℓ) :
    gamma0SwapHom ℓ ⟨g, hg0⟩ ∈ CongruenceSubgroup.Gamma1 N := by
  rw [CongruenceSubgroup.Gamma1_mem] at hg1 ⊢
  refine ⟨hg1.1, hg1.2.1, ?_⟩
  have hc : (ℓ : ℤ) * (g 1 0 / (ℓ : ℤ)) = g 1 0 :=
    Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp hg0)
  have hmod : (ℓ : ZMod N) * ((g 1 0 / (ℓ : ℤ) : ℤ) : ZMod N) = 0 := by
    calc
      (ℓ : ZMod N) * ((g 1 0 / (ℓ : ℤ) : ℤ) : ZMod N)
          = (((ℓ : ℤ) * (g 1 0 / (ℓ : ℤ)) : ℤ) : ZMod N) := by simp
      _ = (g 1 0 : ZMod N) := by rw [hc]
      _ = 0 := hg1.2.2
  have hunit : IsUnit (ℓ : ZMod N) := (ZMod.isUnit_iff_coprime ℓ N).mpr hcop.symm
  exact hunit.mul_right_eq_zero.mp hmod

/-- First edge inclusion $\Gamma_1(N) \cap \Gamma_0(\ell) \hookrightarrow \Gamma_1(N)$. -/
def gamma1InfIncl (N ℓ : ℕ) :
    ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) →*
      CongruenceSubgroup.Gamma1 N where
  toFun h := ⟨h.1, h.2.1⟩
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem gamma1InfIncl_apply (N ℓ : ℕ)
    (h : ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ)) :
    gamma1InfIncl N ℓ h = ⟨h.1, h.2.1⟩ := rfl

/-- Second edge degeneracy homomorphism $\Gamma_1(N) \cap \Gamma_0(\ell) \to \Gamma_1(N)$ for
$\gcd(N, \ell) = 1$. -/
def gamma1SwapHom (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) →*
      CongruenceSubgroup.Gamma1 N where
  toFun h := ⟨gamma0SwapHom ℓ ⟨h.1, h.2.2⟩, gamma0SwapHom_mem_gamma1 hcop h.2.1 h.2.2⟩
  map_one' := Subtype.ext (map_one (gamma0SwapHom ℓ))
  map_mul' x y := by
    apply Subtype.ext
    change gamma0SwapHom ℓ ⟨(x * y).1, (x * y).2.2⟩ =
      gamma0SwapHom ℓ ⟨x.1, x.2.2⟩ * gamma0SwapHom ℓ ⟨y.1, y.2.2⟩
    rw [← map_mul]
    exact congr_arg (gamma0SwapHom ℓ) (Subtype.ext rfl)

@[simp] theorem gamma1SwapHom_apply_coe (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    (h : ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ)) :
    (gamma1SwapHom N ℓ hcop h : SL(2, ℤ)) = gamma0SwapHom ℓ ⟨h.1, h.2.2⟩ := rfl

private theorem gamma1_dvd_entries {N : ℕ} {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma1 N) :
    (N : ℤ) ∣ (g 0 0 - 1) ∧ (N : ℤ) ∣ (g 1 1 - 1) ∧ (N : ℤ) ∣ g 1 0 := by
  obtain ⟨h00, h11, h10⟩ := (CongruenceSubgroup.Gamma1_mem N g).mp hg
  refine ⟨?_, ?_, (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp h10⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, h00, sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one, h11, sub_self]

/-- Standard degeneracy embedding $\Gamma_1(N) \hookrightarrow \Gamma_1(N, \mathbb{Z}[1/\ell])$. -/
def gamma1StdEmb (N ℓ : ℕ) : CongruenceSubgroup.Gamma1 N →* Gamma1ZInv N ℓ where
  toFun g := ⟨sl2StdEmb ℓ g.1, by
    obtain ⟨d00, d11, d10⟩ := gamma1_dvd_entries g.2
    have hN : (N : Localization.Away (ℓ : ℤ)) = algebraMap ℤ _ (N : ℤ) := by simp
    rw [mem_gamma1ZInv_iff, hN]
    refine ⟨?_, ?_, map_dvd (algebraMap ℤ _) d10⟩
    · simpa [map_sub] using map_dvd (algebraMap ℤ (Localization.Away (ℓ : ℤ))) d00
    · simpa [map_sub] using map_dvd (algebraMap ℤ (Localization.Away (ℓ : ℤ))) d11⟩
  map_one' := Subtype.ext (map_one (sl2StdEmb ℓ))
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (sl2StdEmb ℓ) x.1 y.1

@[simp] theorem gamma1StdEmb_apply_coe (N ℓ : ℕ) (g : CongruenceSubgroup.Gamma1 N) :
    (gamma1StdEmb N ℓ g : SL(2, Localization.Away (ℓ : ℤ))) = sl2StdEmb ℓ g.1 := rfl

/-- Conjugate degeneracy embedding $\Gamma_1(N) \hookrightarrow \Gamma_1(N, \mathbb{Z}[1/\ell])$. -/
noncomputable def gamma1ConjEmb (N ℓ : ℕ) : CongruenceSubgroup.Gamma1 N →* Gamma1ZInv N ℓ where
  toFun g := ⟨sl2ConjEmb ℓ g.1, by
    obtain ⟨d00, d11, d10⟩ := gamma1_dvd_entries g.2
    have hN : (N : Localization.Away (ℓ : ℤ)) = algebraMap ℤ _ (N : ℤ) := by simp
    rw [mem_gamma1ZInv_iff, hN]
    refine ⟨?_, ?_, ?_⟩
    · simpa [map_sub] using map_dvd (algebraMap ℤ (Localization.Away (ℓ : ℤ))) d00
    · simpa [map_sub] using map_dvd (algebraMap ℤ (Localization.Away (ℓ : ℤ))) d11
    · rw [sl2ConjEmb_apply_10]
      exact dvd_mul_of_dvd_right (map_dvd (algebraMap ℤ _) d10) _⟩
  map_one' := Subtype.ext (map_one (sl2ConjEmb ℓ))
  map_mul' x y := by
    apply Subtype.ext
    exact map_mul (sl2ConjEmb ℓ) x.1 y.1

@[simp] theorem gamma1ConjEmb_apply_coe (N ℓ : ℕ) (g : CongruenceSubgroup.Gamma1 N) :
    (gamma1ConjEmb N ℓ g : SL(2, Localization.Away (ℓ : ℤ))) = sl2ConjEmb ℓ g.1 := rfl

/-- The level-$N$ congruence amalgam diagram for $\gcd(N, \ell) = 1$. -/
def gamma1AmalgamDiagram (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    Bool → (↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ) →*
      CongruenceSubgroup.Gamma1 N)
  | false => gamma1InfIncl N ℓ
  | true => gamma1SwapHom N ℓ hcop

@[simp] theorem gamma1AmalgamDiagram_false (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    gamma1AmalgamDiagram N ℓ hcop false = gamma1InfIncl N ℓ := rfl

@[simp] theorem gamma1AmalgamDiagram_true (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    gamma1AmalgamDiagram N ℓ hcop true = gamma1SwapHom N ℓ hcop := rfl

/-- Universal homomorphism from the level-$N$ amalgamated free product to
$\Gamma_1(N, \mathbb{Z}[1/\ell])$. -/
noncomputable def amalgamToGamma1ZInv (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ) :
    Monoid.PushoutI (gamma1AmalgamDiagram N ℓ hcop) →* Gamma1ZInv N ℓ :=
  Monoid.PushoutI.lift
    (fun b => match b with
      | false => gamma1StdEmb N ℓ
      | true => gamma1ConjEmb N ℓ)
    ((gamma1StdEmb N ℓ).comp (gamma1InfIncl N ℓ))
    (fun b => by
      cases b
      · rfl
      · ext h : 1
        apply Subtype.ext
        exact (sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom ℓ ⟨h.1, h.2.2⟩).symm)

@[simp] theorem amalgamToGamma1ZInv_of_false (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    (g : CongruenceSubgroup.Gamma1 N) :
    amalgamToGamma1ZInv N ℓ hcop (Monoid.PushoutI.of false g) = gamma1StdEmb N ℓ g := by
  simp [amalgamToGamma1ZInv]

@[simp] theorem amalgamToGamma1ZInv_of_true (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    (g : CongruenceSubgroup.Gamma1 N) :
    amalgamToGamma1ZInv N ℓ hcop (Monoid.PushoutI.of true g) = gamma1ConjEmb N ℓ g := by
  simp [amalgamToGamma1ZInv]

@[simp] theorem amalgamToGamma1ZInv_base (N ℓ : ℕ) (hcop : Nat.Coprime N ℓ)
    (h : ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ)) :
    amalgamToGamma1ZInv N ℓ hcop (Monoid.PushoutI.base (gamma1AmalgamDiagram N ℓ hcop) h) =
      gamma1StdEmb N ℓ ⟨h.1, h.2.1⟩ := by
  simp [amalgamToGamma1ZInv]

/-- For prime $\ell \nmid N$, $\mathrm{SL}_2(\mathbb{Z}) = \Gamma_1(N) \cdot \Gamma_0(\ell)$. -/
theorem exists_gamma1_mul_gamma0 {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    (γ : SL(2, ℤ)) :
    ∃ g₁ ∈ CongruenceSubgroup.Gamma1 N, ∃ h₀ ∈ CongruenceSubgroup.Gamma0 ℓ, γ = g₁ * h₀ := by
  by_cases hc : (ℓ : ℤ) ∣ γ 1 0
  · exact ⟨1, Subgroup.one_mem _, γ, (mem_gamma0_iff_dvd).mpr hc, (one_mul γ).symm⟩
  · have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hndvd_N : ¬ ((ℓ : ℤ) ∣ (N : ℤ)) := by
      rw [Int.ofNat_dvd, ← hℓ.coprime_iff_not_dvd]
      exact hcop.symm
    let K : ℤ := (N : ℤ) ^ 2 * γ 1 0
    have hndvd_K : ¬ ((ℓ : ℤ) ∣ K) := by
      intro hd
      rcases hpz.dvd_or_dvd hd with hN2 | hγ
      · exact hndvd_N (hpz.dvd_of_dvd_pow hN2)
      · exact hc hγ
    have hgcd : (Int.gcd K (ℓ : ℤ) : ℤ) = 1 := by
      have hcopK : Nat.Coprime ℓ K.natAbs :=
        hℓ.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hndvd_K)
      exact_mod_cast hcopK.symm
    let u := Int.gcdA K (ℓ : ℤ)
    let v := Int.gcdB K (ℓ : ℤ)
    have hbez : K * u + (ℓ : ℤ) * v = 1 := by
      have hb := Int.gcd_eq_gcd_ab K (ℓ : ℤ)
      rw [hgcd] at hb
      exact hb.symm
    let m : ℤ := u * ((N : ℤ) * γ 0 0 - γ 1 0)
    let g₁ : SL(2, ℤ) := upperElem (m * (N : ℤ)) * lowerElem (N : ℤ)
    have hg₁ : g₁ ∈ CongruenceSubgroup.Gamma1 N := by
      apply Subgroup.mul_mem
      · rw [CongruenceSubgroup.Gamma1_mem]
        exact ⟨by simp [upperElem], by simp [upperElem], by simp [upperElem]⟩
      · rw [CongruenceSubgroup.Gamma1_mem]
        exact ⟨by simp [lowerElem], by simp [lowerElem], by simp [lowerElem]⟩
    refine ⟨g₁, hg₁, g₁⁻¹ * γ, ?_, (mul_inv_cancel_left g₁ γ).symm⟩
    rw [mem_gamma0_iff_dvd]
    have h10 : (g₁⁻¹ * γ) 1 0 = -(N : ℤ) * γ 0 0 + (1 + m * (N : ℤ) ^ 2) * γ 1 0 := by
      dsimp only [g₁, upperElem, lowerElem]
      rw [mkSL2_mul, mkSL2_inv, sl2_mul_10, mkSL2_10, mkSL2_11]
      ring
    rw [h10]
    refine ⟨-v * ((N : ℤ) * γ 0 0 - γ 1 0), ?_⟩
    dsimp only [m, K] at hbez ⊢
    linear_combination ((N : ℤ) * γ 0 0 - γ 1 0) * hbez

/-- For prime $\ell \nmid N$, $\mathrm{SL}_2(\mathbb{Z}) = \Gamma_1(N) \cdot \Gamma^0(\ell)$. -/
theorem exists_gamma1_mul_gammaUpper0 {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ)
    (γ : SL(2, ℤ)) :
    ∃ g₁ ∈ CongruenceSubgroup.Gamma1 N, ∃ u₀ ∈ GammaUpper0 ℓ, γ = g₁ * u₀ := by
  by_cases hb : (ℓ : ℤ) ∣ γ 0 1
  · exact ⟨1, Subgroup.one_mem _, γ, (mem_gammaUpper0_iff_dvd).mpr hb, (one_mul γ).symm⟩
  · have hpz : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
    have hndvd_N : ¬ ((ℓ : ℤ) ∣ (N : ℤ)) := by
      rw [Int.ofNat_dvd, ← hℓ.coprime_iff_not_dvd]
      exact hcop.symm
    let K : ℤ := (N : ℤ) * γ 0 1
    have hndvd_K : ¬ ((ℓ : ℤ) ∣ K) := fun hd =>
      (hpz.dvd_or_dvd hd).elim hndvd_N hb
    have hgcd : (Int.gcd K (ℓ : ℤ) : ℤ) = 1 := by
      have hcopK : Nat.Coprime ℓ K.natAbs :=
        hℓ.coprime_iff_not_dvd.mpr (mt Int.ofNat_dvd_left.mpr hndvd_K)
      exact_mod_cast hcopK.symm
    let u := Int.gcdA K (ℓ : ℤ)
    let v := Int.gcdB K (ℓ : ℤ)
    have hbez : K * u + (ℓ : ℤ) * v = 1 := by
      have h := Int.gcd_eq_gcd_ab K (ℓ : ℤ)
      rw [hgcd] at h
      exact h.symm
    let m : ℤ := u * (γ 1 1 - γ 0 1)
    let g₁ : SL(2, ℤ) := lowerElem (m * (N : ℤ)) * upperElem 1
    have hg₁ : g₁ ∈ CongruenceSubgroup.Gamma1 N := by
      apply Subgroup.mul_mem
      · rw [CongruenceSubgroup.Gamma1_mem]
        exact ⟨by simp [lowerElem], by simp [lowerElem], by simp [lowerElem]⟩
      · rw [CongruenceSubgroup.Gamma1_mem]
        exact ⟨by simp [upperElem], by simp [upperElem], by simp [upperElem]⟩
    refine ⟨g₁, hg₁, g₁⁻¹ * γ, ?_, (mul_inv_cancel_left g₁ γ).symm⟩
    rw [mem_gammaUpper0_iff_dvd]
    have h01 : (g₁⁻¹ * γ) 0 1 = (1 + m * (N : ℤ)) * γ 0 1 - γ 1 1 := by
      dsimp only [g₁, lowerElem, upperElem]
      rw [mkSL2_mul, mkSL2_inv, sl2_mul_01, mkSL2_00, mkSL2_01]
      ring
    rw [h01]
    refine ⟨-v * (γ 1 1 - γ 0 1), ?_⟩
    dsimp only [m, K] at hbez ⊢
    linear_combination (γ 1 1 - γ 0 1) * hbez

private abbrev sl2Fam : Bool → Type := fun _ => SL(2, ℤ)

private abbrev gamma1Fam (N : ℕ) : Bool → Type := fun _ => CongruenceSubgroup.Gamma1 N

private def mapGamma1Word {N : ℕ} (u : Monoid.CoprodI.Word (gamma1Fam N)) :
    Monoid.CoprodI.Word sl2Fam where
  toList := u.toList.map (fun l => ⟨l.1, l.2.1⟩)
  ne_one := by
    intro l hl
    obtain ⟨⟨i, g⟩, hl', rfl⟩ := List.mem_map.mp hl
    intro h1
    exact u.ne_one ⟨i, g⟩ hl' (Subtype.ext h1)
  chain_ne := by
    have hc := u.chain_ne
    exact List.isChain_map_of_isChain
      (fun l : Σ i : Bool, gamma1Fam N i => (⟨l.1, l.2.1⟩ : Σ _ : Bool, sl2Fam _))
      (fun _ _ h => h) hc

private theorem gamma1AmalgamDiagram_injective {N ℓ : ℕ} (hℓ : ℓ ≠ 0) (hcop : Nat.Coprime N ℓ)
    (b : Bool) : Function.Injective (gamma1AmalgamDiagram N ℓ hcop b) := by
  cases b
  · intro x y h
    exact Subtype.ext (by simpa using congr_arg Subtype.val h)
  · intro x y h
    have hswap : gamma0SwapHom ℓ ⟨x.1, x.2.2⟩ = gamma0SwapHom ℓ ⟨y.1, y.2.2⟩ := by
      simpa using congr_arg Subtype.val h
    have hxy0 := gamma0SwapHom_injective hℓ hswap
    exact Subtype.ext (by simpa using congr_arg Subtype.val hxy0)

private theorem normalWord_reduced {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    {H : Type*} [Group H] {φ : ∀ i, H →* G i}
    {d : Monoid.PushoutI.NormalWord.Transversal φ} (w : Monoid.PushoutI.NormalWord d) :
    Monoid.PushoutI.Reduced φ w.toWord := by
  intro l hl hmem
  have hnorm : l.2 ∈ d.set l.1 := w.normalized l.1 l.2 hl
  have hne1 : l.2 ≠ 1 := w.ne_one l hl
  have hinj := (d.compl l.1).1
  have hpair :
      (⟨l.2, hmem⟩, ⟨1, d.one_mem l.1⟩) =
        ((⟨1, Subgroup.one_mem _⟩, ⟨l.2, hnorm⟩) : ↥(φ l.1).range × ↥(d.set l.1)) :=
    hinj (by simp)
  have h1 : l.2 = 1 := by
    simpa using congr_arg (fun p => (p.2 : G l.1)) hpair.symm
  exact hne1 h1

/-- Injectivity of `amalgamToGamma1ZInv` for prime $\ell$ coprime to $N$. -/
theorem amalgamToGamma1ZInv_injective {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ) :
    Function.Injective (amalgamToGamma1ZInv N ℓ hcop) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨d⟩ :=
    Monoid.PushoutI.NormalWord.transversal_nonempty (gamma1AmalgamDiagram N ℓ hcop)
      (gamma1AmalgamDiagram_injective hℓ.ne_zero hcop)
  let w : Monoid.PushoutI.NormalWord d := Monoid.PushoutI.NormalWord.equiv x
  have hprod : w.prod = x := Monoid.PushoutI.NormalWord.equiv.symm_apply_apply x
  have hred_w := normalWord_reduced w
  let u' := mapGamma1Word w.toWord
  have hred_u' : Monoid.PushoutI.Reduced (sl2AmalgamDiagram ℓ) u' := by
    intro l hl hmem
    obtain ⟨⟨i, g⟩, hgl, rfl⟩ := List.mem_map.mp hl
    apply hred_w ⟨i, g⟩ hgl
    cases i
    · rw [sl2AmalgamDiagram_false, Subgroup.range_subtype] at hmem
      exact ⟨⟨g.1, ⟨g.2, hmem⟩⟩, rfl⟩
    · rw [sl2AmalgamDiagram_true] at hmem
      obtain ⟨h₀, hh₀⟩ := hmem
      have hh₀_g1 : h₀.1 ∈ CongruenceSubgroup.Gamma1 N := by
        obtain ⟨g00, g11, g10⟩ := (CongruenceSubgroup.Gamma1_mem N g.1).mp g.2
        rw [CongruenceSubgroup.Gamma1_mem]
        have heq00 : h₀.1 0 0 = g.1 0 0 := by simpa using congr_arg (· 0 0) hh₀
        have heq11 : h₀.1 1 1 = g.1 1 1 := by simpa using congr_arg (· 1 1) hh₀
        have heq10 : h₀.1 1 0 = (ℓ : ℤ) * g.1 1 0 := by
          have h10 := congr_arg (fun M : SL(2, ℤ) => (ℓ : ℤ) * M 1 0) hh₀
          simp only [gamma0SwapHom_apply_10] at h10
          rwa [Int.mul_ediv_cancel' ((mem_gamma0_iff_dvd).mp h₀.2)] at h10
        rw [heq00, heq11, heq10, Int.cast_mul, g10, mul_zero]
        exact ⟨g00, g11, rfl⟩
      exact ⟨⟨h₀.1, ⟨hh₀_g1, h₀.2⟩⟩, Subtype.ext (by simpa using hh₀)⟩
  have heval_u' :
      ∀ u : Monoid.CoprodI.Word (gamma1Fam N),
        amalgamToSl2ZInv ℓ (Monoid.PushoutI.ofCoprodI (mapGamma1Word u).prod) =
          (amalgamToGamma1ZInv N ℓ hcop (Monoid.PushoutI.ofCoprodI u.prod)).1 := by
    intro u
    induction u using Monoid.CoprodI.Word.consRecOn with
    | empty =>
      simp [mapGamma1Word, Monoid.CoprodI.Word.empty, Monoid.CoprodI.Word.prod]
    | cons i g u_tl hIdx hg1 ih =>
      have hmap_prod :
          Monoid.PushoutI.ofCoprodI (φ := sl2AmalgamDiagram ℓ)
              (mapGamma1Word (Monoid.CoprodI.Word.cons g u_tl hIdx hg1)).prod =
            Monoid.PushoutI.of i g.1 *
              Monoid.PushoutI.ofCoprodI (mapGamma1Word u_tl).prod := by
        simp [mapGamma1Word, Monoid.CoprodI.Word.cons, Monoid.CoprodI.Word.prod]
      rw [hmap_prod, Monoid.CoprodI.Word.prod_cons, map_mul, map_mul, map_mul,
        Subgroup.coe_mul, Monoid.PushoutI.ofCoprodI_of, ih]
      cases i
      · simp
      · simp
  have hmem_base :
      Monoid.PushoutI.ofCoprodI u'.prod ∈ (Monoid.PushoutI.base (sl2AmalgamDiagram ℓ)).range := by
    refine ⟨⟨(w.head⁻¹).1, (w.head⁻¹).2.2⟩, ?_⟩
    apply amalgamToSl2ZInv_injective hℓ
    rw [amalgamToSl2ZInv_base, heval_u']
    have hx1 := congr_arg Subtype.val hx
    rw [← hprod, Monoid.PushoutI.NormalWord.prod, map_mul, Subgroup.coe_mul,
      amalgamToGamma1ZInv_base] at hx1
    change sl2StdEmb ℓ (w.head⁻¹).1 = _
    apply mul_left_cancel (a := sl2StdEmb ℓ w.head.1)
    rw [← map_mul, Subgroup.coe_inv, mul_inv_cancel, map_one]
    exact hx1.symm
  have hu'_empty : u' = .empty :=
    hred_u'.eq_empty_of_mem_range (sl2AmalgamDiagram_injective hℓ.ne_zero) hmem_base
  have hw_empty : w.toWord = .empty := by
    apply Monoid.CoprodI.Word.ext
    have hlen := congr_arg (List.length ∘ Monoid.CoprodI.Word.toList) hu'_empty
    simp only [Function.comp_apply, u', mapGamma1Word, List.length_map,
      Monoid.CoprodI.Word.empty] at hlen
    exact List.eq_nil_of_length_eq_zero hlen
  have hx_base : x = Monoid.PushoutI.base (gamma1AmalgamDiagram N ℓ hcop) w.head := by
    rw [← hprod, Monoid.PushoutI.NormalWord.prod, hw_empty, Monoid.CoprodI.Word.prod_empty,
      map_one, mul_one]
  rw [hx_base, amalgamToGamma1ZInv_base] at hx
  have hx1 : sl2StdEmb ℓ w.head.1 = sl2StdEmb ℓ 1 := by
    simpa using congr_arg Subtype.val hx
  have hhead1 : w.head.1 = 1 := sl2StdEmb_injective hℓ.ne_zero hx1
  have hhead : w.head = 1 := Subtype.ext hhead1
  rw [hx_base, hhead, map_one]

private noncomputable def evalBranchList (ℓ : ℕ) :
    List (Bool × SL(2, ℤ)) → SL(2, Localization.Away (ℓ : ℤ))
  | [] => 1
  | (false, γ) :: tl => sl2StdEmb ℓ γ * evalBranchList ℓ tl
  | (true, γ) :: tl => sl2ConjEmb ℓ γ * evalBranchList ℓ tl

private theorem evalBranchList_append (ℓ : ℕ) (L₁ L₂ : List (Bool × SL(2, ℤ))) :
    evalBranchList ℓ (L₁ ++ L₂) = evalBranchList ℓ L₁ * evalBranchList ℓ L₂ := by
  induction L₁ with
  | nil => simp [evalBranchList]
  | cons hd tl ih =>
    rcases hd with ⟨b, γ⟩
    cases b
    · simp only [List.cons_append, evalBranchList, ih, mul_assoc]
    · simp only [List.cons_append, evalBranchList, ih, mul_assoc]

/-- Surjectivity of `amalgamToGamma1ZInv` for prime $\ell$ coprime to $N$. -/
theorem amalgamToGamma1ZInv_surjective {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ) :
    Function.Surjective (amalgamToGamma1ZInv N ℓ hcop) := by
  let K : Subgroup SL(2, Localization.Away (ℓ : ℤ)) :=
    (amalgamToGamma1ZInv N ℓ hcop).range.map (Gamma1ZInv N ℓ).subtype
  have hStdK : ∀ {g : SL(2, ℤ)}, g ∈ CongruenceSubgroup.Gamma1 N → sl2StdEmb ℓ g ∈ K :=
    fun hg => ⟨gamma1StdEmb N ℓ ⟨_, hg⟩, ⟨Monoid.PushoutI.of false ⟨_, hg⟩,
      amalgamToGamma1ZInv_of_false N ℓ hcop _⟩, rfl⟩
  have hConjK : ∀ {g : SL(2, ℤ)}, g ∈ CongruenceSubgroup.Gamma1 N → sl2ConjEmb ℓ g ∈ K :=
    fun hg => ⟨gamma1ConjEmb N ℓ ⟨_, hg⟩, ⟨Monoid.PushoutI.of true ⟨_, hg⟩,
      amalgamToGamma1ZInv_of_true N ℓ hcop _⟩, rfl⟩
  have hexists_list : ∀ g : SL(2, Localization.Away (ℓ : ℤ)),
      ∃ L : List (Bool × SL(2, ℤ)), evalBranchList ℓ L = g := by
    intro g
    obtain ⟨x, rfl⟩ := amalgamToSl2ZInv_surjective hℓ g
    induction x using Monoid.PushoutI.induction_on with
    | of i γ =>
      cases i
      · exact ⟨[(false, γ)], by simp [evalBranchList]⟩
      · exact ⟨[(true, γ)], by simp [evalBranchList]⟩
    | base h => exact ⟨[(false, h.1)], by simp [evalBranchList]⟩
    | mul x₁ x₂ ih₁ ih₂ =>
      obtain ⟨L₁, hL₁⟩ := ih₁
      obtain ⟨L₂, hL₂⟩ := ih₂
      exact ⟨L₁ ++ L₂, by rw [evalBranchList_append, hL₁, hL₂, map_mul]⟩
  have hpush : ∀ L : List (Bool × SL(2, ℤ)),
      ∃ h : CongruenceSubgroup.Gamma0 ℓ, ∃ k ∈ K,
        evalBranchList ℓ L = sl2StdEmb ℓ h.1 * k := by
    intro L
    induction L with
    | nil => exact ⟨1, 1, K.one_mem, by simp [evalBranchList]⟩
    | cons hd tl ih =>
      obtain ⟨h, k, hk, htl⟩ := ih
      rcases hd with ⟨b, γ⟩
      cases b
      · obtain ⟨g₁, hg₁, h₀, hh₀, hfac⟩ := exists_gamma1_mul_gamma0 hℓ hcop (γ * h.1)⁻¹
        have heq_γh : γ * h.1 = h₀⁻¹ * g₁⁻¹ := by
          simpa [mul_inv_rev] using congr_arg Inv.inv hfac
        refine ⟨⟨h₀⁻¹, Subgroup.inv_mem _ hh₀⟩, sl2StdEmb ℓ g₁⁻¹ * k,
          K.mul_mem (hStdK (Subgroup.inv_mem _ hg₁)) hk, ?_⟩
        simp only [evalBranchList, htl, ← mul_assoc, ← map_mul, heq_γh]
      · obtain ⟨g₁, hg₁, u₀, hu₀, hfac⟩ :=
          exists_gamma1_mul_gammaUpper0 hℓ hcop (γ * gamma0SwapHom ℓ h)⁻¹
        have heq_γh : γ * gamma0SwapHom ℓ h = u₀⁻¹ * g₁⁻¹ := by
          simpa [mul_inv_rev] using congr_arg Inv.inv hfac
        have hu₀_inv : u₀⁻¹ ∈ (gamma0SwapHom ℓ).range := by
          rw [gamma0SwapHom_range hℓ.ne_zero]
          exact Subgroup.inv_mem _ hu₀
        obtain ⟨h', hh'⟩ := hu₀_inv
        refine ⟨h', sl2ConjEmb ℓ g₁⁻¹ * k,
          K.mul_mem (hConjK (Subgroup.inv_mem _ hg₁)) hk, ?_⟩
        calc
          evalBranchList ℓ ((true, γ) :: tl)
              = sl2ConjEmb ℓ γ * (sl2StdEmb ℓ h.1 * k) := by rw [evalBranchList, htl]
          _ = (sl2ConjEmb ℓ γ * sl2ConjEmb ℓ (gamma0SwapHom ℓ h)) * k := by
                rw [sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom, mul_assoc]
          _ = sl2ConjEmb ℓ (u₀⁻¹ * g₁⁻¹) * k := by rw [← map_mul, heq_γh]
          _ = sl2StdEmb ℓ h'.1 * (sl2ConjEmb ℓ g₁⁻¹ * k) := by
                rw [map_mul, ← hh', ← sl2StdEmb_eq_sl2ConjEmb_gamma0SwapHom, mul_assoc]
  intro g
  obtain ⟨L, hL⟩ := hexists_list g.1
  obtain ⟨h, k, hkK, hfac⟩ := hpush L
  have hk_g1 : k ∈ Gamma1ZInv N ℓ := by
    obtain ⟨k₀, _, rfl⟩ := hkK
    exact k₀.2
  have hstd_mem : sl2StdEmb ℓ h.1 ∈ Gamma1ZInv N ℓ := by
    have heq : sl2StdEmb ℓ h.1 = g.1 * k⁻¹ := by
      rw [← hL, hfac, mul_inv_cancel_right]
    exact heq ▸ (Gamma1ZInv N ℓ).mul_mem g.2 ((Gamma1ZInv N ℓ).inv_mem hk_g1)
  have hh_g1 : h.1 ∈ CongruenceSubgroup.Gamma1 N := by
    obtain ⟨h10, h11⟩ := (mem_gamma1ZInv_iff_zInvToZMod hcop).mp hstd_mem
    simp only [sl2StdEmb_apply, zInvToZMod_algebraMap] at h10 h11
    have hdet := congr_arg (Int.castRingHom (ZMod N)) (sl2_det_expl h.1)
    simp only [map_sub, map_mul, map_one, Int.coe_castRingHom, h11, h10, mul_one, mul_zero,
      sub_zero] at hdet
    exact (CongruenceSubgroup.Gamma1_mem N h.1).mpr ⟨hdet, h11, h10⟩
  have hgK : g.1 ∈ K := by
    rw [← hL, hfac]
    exact K.mul_mem (hStdK hh_g1) hkK
  obtain ⟨g', ⟨w, hw⟩, hg'eq⟩ := hgK
  exact ⟨w, hw.trans (Subtype.ext hg'eq)⟩

/-- Bijectivity of `amalgamToGamma1ZInv` for prime $\ell$ coprime to $N$. -/
theorem amalgamToGamma1ZInv_bijective {N ℓ : ℕ} (hℓ : Nat.Prime ℓ) (hcop : Nat.Coprime N ℓ) :
    Function.Bijective (amalgamToGamma1ZInv N ℓ hcop) :=
  ⟨amalgamToGamma1ZInv_injective hℓ hcop, amalgamToGamma1ZInv_surjective hℓ hcop⟩

/-- **Level-$N$ Congruence Amalgam Decomposition**:
for every prime $\ell$ coprime to $N$, the level-$N$ degeneracy maps induce a canonical group
isomorphism
$\Gamma_1(N) *_{\Gamma_1(N) \cap \Gamma_0(\ell)} \Gamma_1(N) \xrightarrow{\sim}
\Gamma_1(N, \mathbb{Z}[1/\ell])$. -/
noncomputable def gamma1ZInvEquivAmalgam {N ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hcop : Nat.Coprime N ℓ) :
    Monoid.PushoutI (gamma1AmalgamDiagram N ℓ hcop) ≃* Gamma1ZInv N ℓ :=
  MulEquiv.ofBijective (amalgamToGamma1ZInv N ℓ hcop) (amalgamToGamma1ZInv_bijective hℓ hcop)

theorem gamma1ZInv_equiv_amalgam_apply {N ℓ : ℕ} (hℓ : Nat.Prime ℓ)
    (hcop : Nat.Coprime N ℓ) (x : Monoid.PushoutI (gamma1AmalgamDiagram N ℓ hcop)) :
    gamma1ZInvEquivAmalgam hℓ hcop x = amalgamToGamma1ZInv N ℓ hcop x := rfl

/-! ### 3. Concrete Witnesses at $(N, \ell) = (3, 2), (5, 3)$ and Coprimality Sharpness -/

/-- Concrete evaluation of `zInvToZMod` at $(N, \ell) = (3, 2)$: $2^{-1} \equiv 2 \pmod 3$. -/
theorem zInvToZMod_three_two_invSelf :
    zInvToZMod 3 2 (by decide)
      (IsLocalization.Away.invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ)) = 2 := by
  have h := congr_arg (zInvToZMod 3 2 (by decide))
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (2 : ℤ)) (2 : ℤ))
  have hmap :
      zInvToZMod 3 2 (by decide) (algebraMap ℤ (Localization.Away (2 : ℤ)) (2 : ℤ)) =
        ((2 : ℤ) : ZMod 3) :=
    zInvToZMod_algebraMap 3 2 (by decide) 2
  rw [map_mul, map_one, hmap] at h
  have h2 : ((2 : ℤ) : ZMod 3) * 2 = 1 := by decide
  have hu : IsUnit ((2 : ℤ) : ZMod 3) := isUnit_iff_exists_inv.mpr ⟨2, h2⟩
  exact hu.mul_left_cancel (h.trans h2.symm)

/-- Concrete evaluation of `zInvToZMod` at $(N, \ell) = (5, 3)$: $3^{-1} \equiv 2 \pmod 5$. -/
theorem zInvToZMod_five_three_invSelf :
    zInvToZMod 5 3 (by decide)
      (IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)) = 2 := by
  have h := congr_arg (zInvToZMod 5 3 (by decide))
    (IsLocalization.Away.mul_invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ))
  have hmap :
      zInvToZMod 5 3 (by decide) (algebraMap ℤ (Localization.Away (3 : ℤ)) (3 : ℤ)) =
        ((3 : ℤ) : ZMod 5) :=
    zInvToZMod_algebraMap 5 3 (by decide) 3
  rw [map_mul, map_one, hmap] at h
  have h3 : ((3 : ℤ) : ZMod 5) * 2 = 1 := by decide
  have hu : IsUnit ((3 : ℤ) : ZMod 5) := isUnit_iff_exists_inv.mpr ⟨2, h3⟩
  exact hu.mul_left_cancel (h.trans h3.symm)

/-- Non-integral witness 1 in $\Gamma_1(3, \mathbb{Z}[1/2])$:
$\alpha_2(T) = \begin{pmatrix} 1 & 1/2 \\ 0 & 1 \end{pmatrix}$. -/
theorem conjUpper_mem_gamma1ZInv_three_two :
    sl2ConjEmb 2 ModularGroup.T ∈ Gamma1ZInv 3 2 ∧
      sl2ConjEmb 2 ModularGroup.T ∉ (sl2StdEmb 2).range := by
  constructor
  · have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 3 := by
      rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
      decide
    exact (gamma1ConjEmb 3 2 ⟨ModularGroup.T, hT⟩).2
  · rintro ⟨g, hg⟩
    have h01 : sl2StdEmb 2 g 0 1 = sl2ConjEmb 2 ModularGroup.T 0 1 := by rw [hg]
    have hT01 : ModularGroup.T 0 1 = 1 := rfl
    rw [sl2StdEmb_apply, sl2ConjEmb_apply_01, hT01, map_one, one_mul] at h01
    refine not_boundedPole_zero_of_exactPole_succ (by decide : 2 ≠ 0) exactPole_two_invSelf
      ⟨g 0 1, ?_⟩
    rw [pow_zero, map_one, mul_one]
    exact h01.symm

/-- Non-integral witness 2 in $\Gamma_1(5, \mathbb{Z}[1/3])$:
$\alpha_3(T) = \begin{pmatrix} 1 & 1/3 \\ 0 & 1 \end{pmatrix}$. -/
theorem conjUpper_mem_gamma1ZInv_five_three :
    sl2ConjEmb 3 ModularGroup.T ∈ Gamma1ZInv 5 3 ∧
      sl2ConjEmb 3 ModularGroup.T ∉ (sl2StdEmb 3).range := by
  constructor
  · have hT : ModularGroup.T ∈ CongruenceSubgroup.Gamma1 5 := by
      rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
      decide
    exact (gamma1ConjEmb 5 3 ⟨ModularGroup.T, hT⟩).2
  · rintro ⟨g, hg⟩
    have h01 : sl2StdEmb 3 g 0 1 = sl2ConjEmb 3 ModularGroup.T 0 1 := by rw [hg]
    have hT01 : ModularGroup.T 0 1 = 1 := rfl
    rw [sl2StdEmb_apply, sl2ConjEmb_apply_01, hT01, map_one, one_mul] at h01
    have hex3 :
        ExactPole 3 1 (IsLocalization.Away.invSelf (S := Localization.Away (3 : ℤ)) (3 : ℤ)) := by
      refine ⟨1, by decide, ?_⟩
      rw [pow_one, map_one, mul_comm]
      exact IsLocalization.Away.mul_invSelf (3 : ℤ)
    refine not_boundedPole_zero_of_exactPole_succ (by decide : 3 ≠ 0) hex3
      ⟨g 0 1, ?_⟩
    rw [pow_zero, map_one, mul_one]
    exact h01.symm

/-- Explicit $\Gamma_1(3) \cdot \Gamma_0(2)$ factorization of $S$:
$S = \begin{pmatrix} -2 & 1 \\ -3 & 1 \end{pmatrix}
\begin{pmatrix} -1 & -1 \\ -2 & -3 \end{pmatrix}$. -/
theorem modularS_mem_gamma1_three_mul_gamma0_two :
    ∃ g₁ ∈ CongruenceSubgroup.Gamma1 3, ∃ h₀ ∈ CongruenceSubgroup.Gamma0 2,
      ModularGroup.S = g₁ * h₀ ∧ ModularGroup.S ∉ CongruenceSubgroup.Gamma0 2 := by
  let g₁ : SL(2, ℤ) := mkSL2 (-2) 1 (-3) 1 (by decide)
  let h₀ : SL(2, ℤ) := mkSL2 (-1) (-1) (-2) (-3) (by decide)
  refine ⟨g₁, ?_, h₀, ?_, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    decide
  · rw [mem_gamma0_iff_dvd]
    exact ⟨-1, by decide⟩
  · exact sl2_ext (by simp [g₁, h₀, sl2_mul_00, ModularGroup.coe_S])
      (by simp [g₁, h₀, sl2_mul_01, ModularGroup.coe_S])
      (by simp [g₁, h₀, sl2_mul_10, ModularGroup.coe_S])
      (by simp [g₁, h₀, sl2_mul_11, ModularGroup.coe_S])
  · rw [mem_gamma0_iff_dvd, ModularGroup.coe_S]
    decide

/-- Explicit $\Gamma_1(5) \cdot \Gamma_0(3)$ factorization of $S$:
$S = \begin{pmatrix} -24 & -5 \\ 5 & 1 \end{pmatrix}
\begin{pmatrix} 5 & -1 \\ -24 & 5 \end{pmatrix}$. -/
theorem modularS_mem_gamma1_five_mul_gamma0_three :
    ∃ g₁ ∈ CongruenceSubgroup.Gamma1 5, ∃ h₀ ∈ CongruenceSubgroup.Gamma0 3,
      ModularGroup.S = g₁ * h₀ ∧ ModularGroup.S ∉ CongruenceSubgroup.Gamma0 3 := by
  let g₁ : SL(2, ℤ) := mkSL2 (-24) (-5) 5 1 (by decide)
  let h₀ : SL(2, ℤ) := mkSL2 5 (-1) (-24) 5 (by decide)
  refine ⟨g₁, ?_, h₀, ?_, ?_, ?_⟩
  · rw [CongruenceSubgroup.Gamma1_mem]
    decide
  · rw [mem_gamma0_iff_dvd]
    exact ⟨-8, by decide⟩
  · exact sl2_ext (by simp [g₁, h₀, sl2_mul_00, ModularGroup.coe_S])
      (by simp [g₁, h₀, sl2_mul_01, ModularGroup.coe_S])
      (by simp [g₁, h₀, sl2_mul_10, ModularGroup.coe_S])
      (by simp [g₁, h₀, sl2_mul_11, ModularGroup.coe_S])
  · rw [mem_gamma0_iff_dvd, ModularGroup.coe_S]
    decide

/-- Concrete evaluation of the level-$N$ amalgam isomorphism at $(N, \ell) = (3, 2)$ on the
conjugate transvection $\alpha_2(T) \in \Gamma_1(3, \mathbb{Z}[1/2])$. -/
theorem gamma1ZInv_equiv_amalgam_three_two_of_true :
    (gamma1ZInvEquivAmalgam Nat.prime_two (by decide : Nat.Coprime 3 2)
      (Monoid.PushoutI.of true
        ⟨ModularGroup.T, by
          rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
          decide⟩) :
      SL(2, Localization.Away (2 : ℤ))) = sl2ConjEmb 2 ModularGroup.T := by
  rw [gamma1ZInv_equiv_amalgam_apply, amalgamToGamma1ZInv_of_true, gamma1ConjEmb_apply_coe]

/-- Concrete evaluation of the level-$N$ amalgam isomorphism at $(N, \ell) = (5, 3)$ on the
conjugate transvection $\alpha_3(T) \in \Gamma_1(5, \mathbb{Z}[1/3])$. -/
theorem gamma1ZInv_equiv_amalgam_five_three_of_true :
    (gamma1ZInvEquivAmalgam Nat.prime_three (by decide : Nat.Coprime 5 3)
      (Monoid.PushoutI.of true
        ⟨ModularGroup.T, by
          rw [CongruenceSubgroup.Gamma1_mem, ModularGroup.coe_T]
          decide⟩) :
      SL(2, Localization.Away (3 : ℤ))) = sl2ConjEmb 3 ModularGroup.T := by
  rw [gamma1ZInv_equiv_amalgam_apply, amalgamToGamma1ZInv_of_true, gamma1ConjEmb_apply_coe]

/-- Sharpness at $N = \ell = 2$: $T_-(2) = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} \in
\Gamma_1(2) \cap \Gamma_0(2)$, yet `gamma0SwapHom 2` maps it to $T_-(1) \notin \Gamma_1(2)$. -/
theorem gamma0SwapHom_not_mem_gamma1_two :
    ∃ h : ↥(CongruenceSubgroup.Gamma1 2 ⊓ CongruenceSubgroup.Gamma0 2),
      gamma0SwapHom 2 ⟨h.1, h.2.2⟩ ∉ CongruenceSubgroup.Gamma1 2 := by
  let g : SL(2, ℤ) := lowerElem 2
  have hg1 : g ∈ CongruenceSubgroup.Gamma1 2 := by
    rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by decide, by decide, by decide⟩
  have hg0 : g ∈ CongruenceSubgroup.Gamma0 2 := (mem_gamma0_iff_dvd).mpr ⟨1, rfl⟩
  refine ⟨⟨g, ⟨hg1, hg0⟩⟩, ?_⟩
  rw [CongruenceSubgroup.Gamma1_mem]
  rintro ⟨_, _, h10⟩
  simp only [gamma0SwapHom_apply_10, g, lowerElem, mkSL2_10] at h10
  exact absurd h10 (by decide)

/-- Sharpness at $N = \ell = 3$: $T_-(3) = \begin{pmatrix} 1 & 0 \\ 3 & 1 \end{pmatrix} \in
\Gamma_1(3) \cap \Gamma_0(3)$, yet `gamma0SwapHom 3` maps it to $T_-(1) \notin \Gamma_1(3)$. -/
theorem gamma0SwapHom_not_mem_gamma1_three :
    ∃ h : ↥(CongruenceSubgroup.Gamma1 3 ⊓ CongruenceSubgroup.Gamma0 3),
      gamma0SwapHom 3 ⟨h.1, h.2.2⟩ ∉ CongruenceSubgroup.Gamma1 3 := by
  let g : SL(2, ℤ) := lowerElem 3
  have hg1 : g ∈ CongruenceSubgroup.Gamma1 3 := by
    rw [CongruenceSubgroup.Gamma1_mem]
    exact ⟨by decide, by decide, by decide⟩
  have hg0 : g ∈ CongruenceSubgroup.Gamma0 3 := (mem_gamma0_iff_dvd).mpr ⟨1, rfl⟩
  refine ⟨⟨g, ⟨hg1, hg0⟩⟩, ?_⟩
  rw [CongruenceSubgroup.Gamma1_mem]
  rintro ⟨_, _, h10⟩
  simp only [gamma0SwapHom_apply_10, g, lowerElem, mkSL2_10] at h10
  exact absurd h10 (by decide)

/-- **Exact Sharpness Criterion for $\gcd(N, \ell) = 1$**: for $N \ne 0$ and prime $\ell$,
`gamma0SwapHom ℓ` maps $\Gamma_1(N) \cap \Gamma_0(\ell)$ into $\Gamma_1(N)$ if and only if
$\gcd(N, \ell) = 1$. -/
theorem forall_gamma0SwapHom_mem_gamma1_iff_coprime {N ℓ : ℕ} (hN : N ≠ 0) (hℓ : Nat.Prime ℓ) :
    (∀ h : ↥(CongruenceSubgroup.Gamma1 N ⊓ CongruenceSubgroup.Gamma0 ℓ),
      gamma0SwapHom ℓ ⟨h.1, h.2.2⟩ ∈ CongruenceSubgroup.Gamma1 N) ↔
      Nat.Coprime N ℓ := by
  constructor
  · intro H
    rw [Nat.coprime_comm, hℓ.coprime_iff_not_dvd]
    rintro ⟨m, rfl⟩
    have hm0 : m ≠ 0 := fun hm => hN (by simp [hm])
    let g : SL(2, ℤ) := lowerElem ((ℓ * m : ℕ) : ℤ)
    have hg1 : g ∈ CongruenceSubgroup.Gamma1 (ℓ * m) := by
      rw [CongruenceSubgroup.Gamma1_mem]
      refine ⟨by simp [g, lowerElem], by simp [g, lowerElem], ?_⟩
      change (((ℓ * m : ℕ) : ℤ) : ZMod (ℓ * m)) = 0
      rw [Int.cast_natCast, ZMod.natCast_self]
    have hg0 : g ∈ CongruenceSubgroup.Gamma0 ℓ := by
      rw [mem_gamma0_iff_dvd]
      exact ⟨m, by simp [g, lowerElem]⟩
    have hmem := H ⟨g, ⟨hg1, hg0⟩⟩
    obtain ⟨_, _, h10⟩ := (CongruenceSubgroup.Gamma1_mem (ℓ * m) _).mp hmem
    have hdiv : g 1 0 / (ℓ : ℤ) = (m : ℤ) := by
      change ((ℓ : ℤ) * (m : ℤ)) / (ℓ : ℤ) = (m : ℤ)
      exact Int.mul_ediv_cancel_left (m : ℤ) (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    rw [gamma0SwapHom_apply_10, hdiv, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.ofNat_dvd] at h10
    have hlt : m < ℓ * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm0) hℓ.one_lt
    exact Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hm0) hlt h10
  · intro hcop h
    exact gamma0SwapHom_mem_gamma1 hcop h.2.1 h.2.2

end ModularityLifting.IharaCongruence.CongruenceAmalgam
