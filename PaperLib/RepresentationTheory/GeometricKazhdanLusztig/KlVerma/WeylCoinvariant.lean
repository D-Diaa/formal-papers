module

public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.WeylFrobenius
public import PaperLib.RepresentationTheory.GeometricKazhdanLusztig.KlVerma.WeylGlueing
public import TauCeti.LinearAlgebra.SymmetricAlgebra.DividedDifference

/-!
# Weyl Coinvariant Algebra: Wall Decomposition and Frobenius Duality

For a finite-dimensional semisimple Lie algebra `L` with non-degenerate Killing form over an
algebraically closed field `K` of characteristic zero, a Cartan subalgebra `H`, and a base `b` of
`RS := LieAlgebra.IsKilling.rootSystem H` with Weyl group `W := RS.weylGroup`, let
`C := weylCoinvariant H = S(H) ⧸ weylHilbertIdeal H`.

For every root `α : H.root` with simple reflection `s := s_α ∈ W`, this module proves:
1. The `W`-action descends to `weylCoinvariantAct H w : C ≃ₐ[K] C`, defining the wall-invariant
   coinvariant subalgebra `C^s := weylWallCoinvariant H α`.
2. The divided difference operator `∂_α : S(H) →ₗ[K] S(H)` preserves `weylHilbertIdeal H` and
   descends to a `C^s`-linear map `weylCoinvariantDividedDiff H α : C →ₗ[C^s] C^s`.
3. **Free rank-2 wall decomposition**: `weylCoinvariantWallEquiv H α : C ≃ₗ[C^s] C^s × C^s`,
   exhibiting `C` as a free `C^s`-module of rank `2` with basis `{1, ℓ_α}` (`ℓ_α = ½ ι(α^∨)`),
   and hence `dim_K C^s = |W| / 2`.
4. **Frobenius property of `C^s`**: `weylWallCoinvariantFrobeniusEquiv b α : C^s ≃ₗ[K] Dual K C^s`
   given by `a ↦ (x ↦ tr (a * x * ℓ_α))`, and hence `dim_K Hom_{C^s}(V, C^s) = dim_K V` for every
   finite-dimensional `C^s`-module `V`.

Together with `FormalInverse`, `WeylReflections`, `WeylFrobenius`, and `WeylGlueing`, this
completes the entire Soergel commutative-algebra package (coinvariant Frobenius duality, wall
rank-2 decomposition & Frobenius property, hyperplane-glueing `V₁ = V₂`, and formal IFT at
regular and wall weights).
-/

public section

open LieAlgebra Module SymmetricAlgebra TauCeti TauCeti.SymmetricAlgebra

namespace LieModule

variable {K : Type} {L : Type*} [Field K] [CharZero K] [IsAlgClosed K]
  [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra]

/-! ### 1. Induced Weyl Action and Wall Coinvariant Algebra `C^s` -/

section WallCoinvariant

/-- The `W`-action on `weylCoinvariant H` induced by `weylAct H w` on `SymmetricAlgebra K H`. -/
noncomputable def weylCoinvariantAct (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (w : (IsKilling.rootSystem H).weylGroup) :
    weylCoinvariant H ≃ₐ[K] weylCoinvariant H :=
  have hstab (u : (IsKilling.rootSystem H).weylGroup) :
      (weylHilbertIdeal H).map (weylAct H u).toAlgHom.toRingHom ≤ weylHilbertIdeal H := by
    rw [Ideal.map_le_iff_le_comap, weylHilbertIdeal_def,
      Representation.symmetricAlgebraHilbertIdeal_le_iff]
    intro p hp hairr
    change weylAct H u p ∈ (weylCorootRep H).symmetricAlgebraHilbertIdeal
    have hp_inv : p ∈ linearInvariants H :=
      symmetricAlgebraInvariants_weylCorootRep_eq (H := H) ▸ hp
    rw [weylAct_of_mem_linearInvariants hp_inv u]
    exact (weylCorootRep H).mem_symmetricAlgebraHilbertIdeal_of_mem hp hairr
  have hmap (u : (IsKilling.rootSystem H).weylGroup) :
      (weylHilbertIdeal H).map (weylAct H u).toAlgHom.toRingHom = weylHilbertIdeal H := by
    refine le_antisymm (hstab u) ?_
    have hinv := Ideal.map_mono (f := (weylAct H u).toAlgHom.toRingHom) (hstab u⁻¹)
    rw [Ideal.map_map] at hinv
    have hcomp : (weylAct H u).toAlgHom.toRingHom.comp (weylAct H u⁻¹).toAlgHom.toRingHom =
        RingHom.id _ :=
      RingHom.ext fun p ↦ by
        change weylAct H u (weylAct H u⁻¹ p) = p
        rw [← weylAct_mul, mul_inv_cancel, weylAct_one]
    rw [hcomp, Ideal.map_id] at hinv
    exact hinv
  Ideal.quotientEquivAlg (weylHilbertIdeal H) (weylHilbertIdeal H) (weylAct H w) (hmap w).symm

@[simp]
theorem weylCoinvariantAct_mk (w : (IsKilling.rootSystem H).weylGroup)
    (p : SymmetricAlgebra K H) :
    weylCoinvariantAct H w (Ideal.Quotient.mk (weylHilbertIdeal H) p) =
      Ideal.Quotient.mk (weylHilbertIdeal H) (weylAct H w p) :=
  (rfl)

/-- The `s`-invariant subalgebra `C^s` of `weylCoinvariant H` for a root `α`. -/
noncomputable def weylWallCoinvariant (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (α : H.root) :
    Subalgebra K (weylCoinvariant H) where
  carrier := {x | weylCoinvariantAct H
    (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) x = x}
  mul_mem' {a b} ha hb := by change weylCoinvariantAct H _ (a * b) = a * b; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by change weylCoinvariantAct H _ (a + b) = a + b; rw [map_add, ha, hb]
  algebraMap_mem' r := by
    change weylCoinvariantAct H _ (algebraMap K _ r) = algebraMap K _ r; exact AlgEquiv.commutes _ r

@[simp]
theorem mem_weylWallCoinvariant (α : H.root) (x : weylCoinvariant H) :
    x ∈ weylWallCoinvariant H α ↔
      weylCoinvariantAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) x = x :=
  Iff.rfl

/-- Divided difference operator `∂_α : S(H) →ₗ[K] S(H)` for a root `α`, satisfying
`ι (coroot α) * ∂_α p = p - s_α(p)`. -/
noncomputable def weylDividedDiff (H : LieSubalgebra K L) [H.IsCartanSubalgebra] (α : H.root) :
    SymmetricAlgebra K H →ₗ[K] SymmetricAlgebra K H :=
  SymmetricAlgebra.dividedDifference
    (weylCorootRep H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α))
    ((IsKilling.rootSystem H).coroot α)
    (fun h ↦ by
      rw [weylCorootRep_ofIdx, RootPairing.coreflection_apply, sub_sub_cancel]
      exact Submodule.mem_span_singleton.mpr ⟨_, rfl⟩)
    (isRegular_iff_ne_zero.mpr
      ((map_ne_zero_iff (ι K H) (ι_injective K H)).mpr (coroot_ne_zero α))).left

theorem ι_coroot_mul_weylDividedDiff (α : H.root) (p : SymmetricAlgebra K H) :
    ι K H ((IsKilling.rootSystem H).coroot α) * weylDividedDiff H α p =
      p - weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) p := by
  rw [weylAct_def]
  exact SymmetricAlgebra.ι_mul_dividedDifference p

theorem weylDividedDiff_mul_of_weylAct_eq (α : H.root) {p : SymmetricAlgebra K H}
    (hp : weylAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) p = p)
    (q : SymmetricAlgebra K H) :
    weylDividedDiff H α (p * q) = p * weylDividedDiff H α q := by
  have hℓ : ι K H ((IsKilling.rootSystem H).coroot α) ≠ 0 :=
    (map_ne_zero_iff (ι K H) (ι_injective K H)).mpr (coroot_ne_zero α)
  apply mul_left_cancel₀ hℓ
  rw [ι_coroot_mul_weylDividedDiff, ← mul_assoc, mul_comm (ι K H _) p, mul_assoc,
    ι_coroot_mul_weylDividedDiff, map_mul, hp, mul_sub]

/-- `weylDividedDiff H α p` is `s_α`-invariant for every `p`. -/
theorem weylDividedDiff_mem_weylWallInvariants (α : H.root) (p : SymmetricAlgebra K H) :
    weylDividedDiff H α p ∈ weylWallInvariants H α := by
  rw [mem_weylWallInvariants]
  let RS := IsKilling.rootSystem H
  let s := RootPairing.weylGroup.ofIdx RS α
  have hℓ : ι K H (RS.coroot α) ≠ 0 :=
    (map_ne_zero_iff _ (ι_injective K H)).mpr (coroot_ne_zero α)
  have hs_ℓ : weylAct H s (ι K H (RS.coroot α)) = -ι K H (RS.coroot α) := by
    have hact : weylCorootRep H s (RS.coroot α) = -RS.coroot α := by
      rw [weylCorootRep_ofIdx]; exact RS.coreflection_apply_self α
    rw [weylAct_ι, hact, map_neg]
  have hs_sq : weylAct H s (weylAct H s p) = p := by
    rw [← weylAct_mul, RootPairing.weylGroup.ofIdx_mul_self, weylAct_one]
  apply mul_left_cancel₀ (neg_ne_zero.mpr hℓ)
  rw [← hs_ℓ, ← map_mul, ι_coroot_mul_weylDividedDiff, map_sub, hs_sq, hs_ℓ, neg_mul,
    ι_coroot_mul_weylDividedDiff, neg_sub]

/-- `weylDividedDiff H α` preserves `weylHilbertIdeal H`. -/
theorem weylDividedDiff_mem_weylHilbertIdeal (α : H.root) {p : SymmetricAlgebra K H}
    (hp : p ∈ weylHilbertIdeal H) :
    weylDividedDiff H α p ∈ weylHilbertIdeal H := by
  let J : Ideal (SymmetricAlgebra K H) :=
    { carrier := {x | ∀ q : SymmetricAlgebra K H,
        weylDividedDiff H α (q * x) ∈ weylHilbertIdeal H}
      add_mem' {x y} hx hy q := by rw [mul_add, map_add]; exact Ideal.add_mem _ (hx q) (hy q)
      zero_mem' q := by rw [mul_zero, map_zero]; exact Ideal.zero_mem _
      smul_mem' r {x} hx q := by
        change weylDividedDiff H α (q * (r * x)) ∈ weylHilbertIdeal H
        rw [← mul_assoc]; exact hx (q * r) }
  have hle : weylHilbertIdeal H ≤ J := by
    rw [weylHilbertIdeal_def, Representation.symmetricAlgebraHilbertIdeal_le_iff]
    intro a ha hairr q
    have ha_inv : a ∈ linearInvariants H :=
      symmetricAlgebraInvariants_weylCorootRep_eq (H := H) ▸ ha
    rw [mul_comm q a,
      weylDividedDiff_mul_of_weylAct_eq α (weylAct_of_mem_linearInvariants ha_inv _) q]
    refine Ideal.mul_mem_right _ _ ?_
    rw [weylHilbertIdeal_def]
    exact (weylCorootRep H).mem_symmetricAlgebraHilbertIdeal_of_mem ha hairr
  simpa [one_mul] using hle hp 1

/-- The descended divided difference operator `∂_α : C →ₗ[C^s] C^s` on the coinvariant algebra. -/
noncomputable def weylCoinvariantDividedDiff (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (α : H.root) : weylCoinvariant H →ₗ[weylWallCoinvariant H α] weylWallCoinvariant H α :=
  let raw : weylCoinvariant H →ₗ[K] weylCoinvariant H :=
    Submodule.mapQ ((weylHilbertIdeal H).restrictScalars K)
      ((weylHilbertIdeal H).restrictScalars K)
      (weylDividedDiff H α) (fun _ hp ↦ weylDividedDiff_mem_weylHilbertIdeal α hp)
  have hmem (x : weylCoinvariant H) : raw x ∈ weylWallCoinvariant H α := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change weylCoinvariantAct H _ (Ideal.Quotient.mk _ (weylDividedDiff H α p)) = _
    rw [weylCoinvariantAct_mk]
    exact congrArg (Ideal.Quotient.mk _)
      ((mem_weylWallInvariants α _).mp (weylDividedDiff_mem_weylWallInvariants α p))
  have hsmul (a : weylWallCoinvariant H α) (x : weylCoinvariant H) :
      raw ((a : weylCoinvariant H) * x) = (a : weylCoinvariant H) * raw x := by
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (a : weylCoinvariant H)
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
    let s := RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α
    let p' := (2 : K)⁻¹ • (p + weylAct H s p)
    have hp'_mk : Ideal.Quotient.mk (weylHilbertIdeal H) p' = (a : weylCoinvariant H) := by
      have hact : Ideal.Quotient.mk (weylHilbertIdeal H) (weylAct H s p) =
          (a : weylCoinvariant H) := by rw [← weylCoinvariantAct_mk, hp]; exact a.2
      change Ideal.Quotient.mkₐ K (weylHilbertIdeal H) ((2 : K)⁻¹ • (p + weylAct H s p)) =
        (a : weylCoinvariant H)
      rw [map_smul, map_add]
      change (2 : K)⁻¹ • (Ideal.Quotient.mk (weylHilbertIdeal H) p +
        Ideal.Quotient.mk (weylHilbertIdeal H) (weylAct H s p)) = (a : weylCoinvariant H)
      rw [hp, hact, ← two_smul K, inv_smul_smul₀ (two_ne_zero : (2 : K) ≠ 0)]
    have hp'_fix : weylAct H s p' = p' := by
      change weylAct H s ((2 : K)⁻¹ • (p + weylAct H s p)) = (2 : K)⁻¹ • (p + weylAct H s p)
      rw [map_smul, map_add, ← weylAct_mul, RootPairing.weylGroup.ofIdx_mul_self,
        weylAct_one, add_comm]
    rw [← hp'_mk, ← map_mul]
    change Ideal.Quotient.mk (weylHilbertIdeal H) (weylDividedDiff H α (p' * q)) =
      Ideal.Quotient.mk (weylHilbertIdeal H) p' *
        Ideal.Quotient.mk (weylHilbertIdeal H) (weylDividedDiff H α q)
    rw [← map_mul, weylDividedDiff_mul_of_weylAct_eq α hp'_fix q]
  { toFun x := ⟨raw x, hmem x⟩
    map_add' x y := Subtype.ext (map_add raw x y)
    map_smul' a x := Subtype.ext (hsmul a x) }

@[simp]
theorem weylCoinvariantDividedDiff_mk (α : H.root) (p : SymmetricAlgebra K H) :
    (weylCoinvariantDividedDiff H α (Ideal.Quotient.mk (weylHilbertIdeal H) p) :
      weylCoinvariant H) =
      Ideal.Quotient.mk (weylHilbertIdeal H) (weylDividedDiff H α p) :=
  (rfl)

/-- **Free rank-2 decomposition `C ≃ₗ[C^s] C^s × C^s`** for any root `α`. -/
noncomputable def weylCoinvariantWallEquiv (H : LieSubalgebra K L) [H.IsCartanSubalgebra]
    (α : H.root) :
    weylCoinvariant H ≃ₗ[weylWallCoinvariant H α]
      weylWallCoinvariant H α × weylWallCoinvariant H α :=
  let RS := IsKilling.rootSystem H
  let s := RootPairing.weylGroup.ofIdx RS α
  let ℓR : SymmetricAlgebra K H := (2 : K)⁻¹ • ι K H (RS.coroot α)
  let ℓC : weylCoinvariant H := Ideal.Quotient.mk (weylHilbertIdeal H) ℓR
  have hact_c : weylCorootRep H s (RS.coroot α) = -RS.coroot α := by
    rw [weylCorootRep_ofIdx]; exact RS.coreflection_apply_self α
  have hs_ℓR : weylAct H s ℓR = -ℓR := by
    change weylAct H s ((2 : K)⁻¹ • ι K H (RS.coroot α)) = -((2 : K)⁻¹ • ι K H (RS.coroot α))
    rw [map_smul, weylAct_ι, hact_c, map_neg, smul_neg]
  have hℓ_neg : weylCoinvariantAct H s ℓC = -ℓC := by
    change Ideal.Quotient.mk _ (weylAct H s ℓR) = -Ideal.Quotient.mk _ ℓR
    rw [hs_ℓR, map_neg]
  have hδ_ℓ : weylDividedDiff H α ℓR = 1 := by
    have hℓ_ne : ι K H (RS.coroot α) ≠ 0 :=
      (map_ne_zero_iff (ι K H) (ι_injective K H)).mpr (coroot_ne_zero α)
    apply mul_left_cancel₀ hℓ_ne
    rw [ι_coroot_mul_weylDividedDiff, mul_one]
    change ℓR - weylAct H s ℓR = ι K H (RS.coroot α)
    rw [hs_ℓR, sub_neg_eq_add]
    change (2 : K)⁻¹ • ι K H (RS.coroot α) + (2 : K)⁻¹ • ι K H (RS.coroot α) =
      ι K H (RS.coroot α)
    rw [← two_smul K, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
  have hδ_ℓC : (weylCoinvariantDividedDiff H α ℓC : weylCoinvariant H) = 1 := by
    rw [weylCoinvariantDividedDiff_mk, hδ_ℓ, map_one]
  have hδ_one : (weylCoinvariantDividedDiff H α 1 : weylCoinvariant H) = 0 := by
    have h1 : weylDividedDiff H α 1 = 0 := by
      have hℓ_ne : ι K H (RS.coroot α) ≠ 0 :=
        (map_ne_zero_iff (ι K H) (ι_injective K H)).mpr (coroot_ne_zero α)
      apply mul_left_cancel₀ hℓ_ne
      rw [ι_coroot_mul_weylDividedDiff, map_one, sub_self, mul_zero]
    change (weylCoinvariantDividedDiff H α (Ideal.Quotient.mk (weylHilbertIdeal H) 1) :
      weylCoinvariant H) = 0
    rw [weylCoinvariantDividedDiff_mk, h1, map_zero]
  have hrem_mem (x : weylCoinvariant H) :
      x - ℓC * (weylCoinvariantDividedDiff H α x : weylCoinvariant H) ∈
        weylWallCoinvariant H α := by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change weylCoinvariantAct H s _ = _
    have hfix_δ : weylCoinvariantAct H s
        (weylCoinvariantDividedDiff H α (Ideal.Quotient.mk (weylHilbertIdeal H) p) :
          weylCoinvariant H) =
        (weylCoinvariantDividedDiff H α (Ideal.Quotient.mk (weylHilbertIdeal H) p) :
          weylCoinvariant H) :=
      (weylCoinvariantDividedDiff H α (Ideal.Quotient.mk (weylHilbertIdeal H) p)).2
    rw [map_sub, map_mul, hℓ_neg, hfix_δ, neg_mul, sub_neg_eq_add]
    have hident : ℓC * (weylCoinvariantDividedDiff H α
        (Ideal.Quotient.mk (weylHilbertIdeal H) p) : weylCoinvariant H) +
        ℓC * (weylCoinvariantDividedDiff H α
          (Ideal.Quotient.mk (weylHilbertIdeal H) p) : weylCoinvariant H) =
        Ideal.Quotient.mk (weylHilbertIdeal H) p -
          weylCoinvariantAct H s (Ideal.Quotient.mk (weylHilbertIdeal H) p) := by
      rw [weylCoinvariantDividedDiff_mk, weylCoinvariantAct_mk, ← map_mul, ← map_add, ← map_sub]
      congr 1
      rw [← add_mul]
      have h2ℓ : ℓR + ℓR = ι K H (RS.coroot α) := by
        change (2 : K)⁻¹ • ι K H (RS.coroot α) + (2 : K)⁻¹ • ι K H (RS.coroot α) = _
        rw [← two_smul K, smul_smul, mul_inv_cancel₀ (two_ne_zero : (2 : K) ≠ 0), one_smul]
      rw [h2ℓ, ι_coroot_mul_weylDividedDiff]
    let a := ℓC * (weylCoinvariantDividedDiff H α
      (Ideal.Quotient.mk (weylHilbertIdeal H) p) : weylCoinvariant H)
    let u := Ideal.Quotient.mk (weylHilbertIdeal H) p
    let v := weylCoinvariantAct H s u
    calc v + a = a + a + v - a := by abel
      _ = u - v + v - a := by rw [hident]
      _ = u - a := by abel
  have hδ_lin (a b : weylWallCoinvariant H α) :
      weylCoinvariantDividedDiff H α ((a : weylCoinvariant H) * ℓC + b) = a := by
    rw [map_add]
    have h1 : weylCoinvariantDividedDiff H α ((a : weylCoinvariant H) * ℓC) = a := by
      change weylCoinvariantDividedDiff H α (a • ℓC) = a
      rw [map_smul]
      apply Subtype.ext
      change (a : weylCoinvariant H) * (weylCoinvariantDividedDiff H α ℓC : _) = a
      rw [hδ_ℓC, mul_one]
    have h2 : weylCoinvariantDividedDiff H α (b : weylCoinvariant H) = 0 := by
      have : (b : weylCoinvariant H) = b • (1 : weylCoinvariant H) := by
        change (b : weylCoinvariant H) = (b : weylCoinvariant H) * 1; rw [mul_one]
      rw [this, map_smul]
      apply Subtype.ext
      change (b : weylCoinvariant H) * (weylCoinvariantDividedDiff H α 1 : _) = 0
      rw [hδ_one, mul_zero]
    rw [h1, h2, add_zero]
  { toFun x :=
      (weylCoinvariantDividedDiff H α x,
        ⟨x - ℓC * (weylCoinvariantDividedDiff H α x : weylCoinvariant H), hrem_mem x⟩)
    invFun p := (p.1 : weylCoinvariant H) * ℓC + (p.2 : weylCoinvariant H)
    map_add' x y := by
      apply Prod.ext
      · exact map_add (weylCoinvariantDividedDiff H α) x y
      · apply Subtype.ext
        change x + y - ℓC * ((weylCoinvariantDividedDiff H α (x + y) : weylCoinvariant H)) =
          (x - ℓC * (weylCoinvariantDividedDiff H α x : weylCoinvariant H)) +
            (y - ℓC * (weylCoinvariantDividedDiff H α y : weylCoinvariant H))
        rw [map_add]
        change x + y - ℓC * ((weylCoinvariantDividedDiff H α x : weylCoinvariant H) +
            (weylCoinvariantDividedDiff H α y : weylCoinvariant H)) = _
        ring
    map_smul' a x := by
      apply Prod.ext
      · exact map_smul (weylCoinvariantDividedDiff H α) a x
      · apply Subtype.ext
        change (a : weylCoinvariant H) * x -
            ℓC * (weylCoinvariantDividedDiff H α (a • x) : weylCoinvariant H) =
          (a : weylCoinvariant H) *
            (x - ℓC * (weylCoinvariantDividedDiff H α x : weylCoinvariant H))
        rw [map_smul]
        change (a : weylCoinvariant H) * x -
            ℓC * ((a : weylCoinvariant H) *
              (weylCoinvariantDividedDiff H α x : weylCoinvariant H)) = _
        ring
    left_inv x := by
      change (weylCoinvariantDividedDiff H α x : weylCoinvariant H) * ℓC +
        (x - ℓC * (weylCoinvariantDividedDiff H α x : weylCoinvariant H)) = x
      ring
    right_inv p := by
      apply Prod.ext
      · exact hδ_lin p.1 p.2
      · apply Subtype.ext
        change ((p.1 : weylCoinvariant H) * ℓC + p.2) -
            ℓC * (weylCoinvariantDividedDiff H α
              ((p.1 : weylCoinvariant H) * ℓC + p.2) : weylCoinvariant H) = p.2
        rw [hδ_lin p.1 p.2]; ring }

theorem weylCoinvariantWallEquiv_symm_apply (α : H.root)
    (p : weylWallCoinvariant H α × weylWallCoinvariant H α) :
    (weylCoinvariantWallEquiv H α).symm p =
      (p.1 : weylCoinvariant H) *
        Ideal.Quotient.mk (weylHilbertIdeal H)
          ((2 : K)⁻¹ • ι K H ((IsKilling.rootSystem H).coroot α)) +
        (p.2 : weylCoinvariant H) :=
  (rfl)

/-- `dim_K C^s = |W| / 2` for every root `α`. -/
theorem finrank_weylWallCoinvariant (α : H.root) :
    Module.finrank K (weylWallCoinvariant H α) =
      Nat.card (IsKilling.rootSystem H).weylGroup / 2 := by
  have _ : Finite (IsKilling.rootSystem H).weylGroup :=
    Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
  have _ : FiniteDimensional K (weylCoinvariant H) :=
    Module.finite_of_finrank_pos (by rw [finrank_weylCoinvariant]; exact Nat.card_pos)
  have _ : FiniteDimensional K (weylWallCoinvariant H α) :=
    Module.Finite.of_injective (weylWallCoinvariant H α).val.toLinearMap Subtype.val_injective
  have h1 := ((weylCoinvariantWallEquiv H α).restrictScalars K).finrank_eq
  rw [Module.finrank_prod, finrank_weylCoinvariant] at h1
  omega

/-- The Frobenius trace on `weylCoinvariant H` negates under any simple reflection `s_α`. -/
private lemma weylCoinvariantTrace_weylCoinvariantAct_ofIdx (b : (IsKilling.rootSystem H).Base)
    (α : H.root) (x : weylCoinvariant H) :
    weylCoinvariantTrace b
      (weylCoinvariantAct H (RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) α) x) =
      -weylCoinvariantTrace b x := by
  let RS := IsKilling.rootSystem H
  let s := RootPairing.weylGroup.ofIdx RS α
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [weylCoinvariantAct_mk, weylCoinvariantTrace_mk, weylCoinvariantTrace_mk]
  have hD : (weylDiscriminantDiv b (weylAct H s p) : SymmetricAlgebra K H) =
      -(weylDiscriminantDiv b p : SymmetricAlgebra K H) := by
    apply mul_left_cancel₀ (weylDiscriminant_ne_zero b)
    rw [mul_neg, weylDiscriminant_mul_weylDiscriminantDiv,
      weylDiscriminant_mul_weylDiscriminantDiv, weylSkewSymmetrizer_weylAct, weylSign_ofIdx]
    simp
  rw [hD, map_neg]

/-- **Frobenius property of `C^s`**: `a ↦ (x ↦ tr (a * x * ℓ_α))` is a `K`-linear isomorphism
`C^s ≃ₗ[K] Module.Dual K C^s`. -/
noncomputable def weylWallCoinvariantFrobeniusEquiv (b : (IsKilling.rootSystem H).Base)
    (α : H.root) :
    weylWallCoinvariant H α ≃ₗ[K] Module.Dual K (weylWallCoinvariant H α) := by
  have _ : Finite (IsKilling.rootSystem H).weylGroup :=
    Finite.of_injective _ (IsKilling.rootSystem H).weylGroupToPerm_injective
  let Cs := weylWallCoinvariant H α
  let C := weylCoinvariant H
  let RS := IsKilling.rootSystem H
  let s := RootPairing.weylGroup.ofIdx RS α
  let ℓC : C := Ideal.Quotient.mk (weylHilbertIdeal H) ((2 : K)⁻¹ • ι K H (RS.coroot α))
  have htr_cs (a : Cs) : weylCoinvariantTrace b (a : C) = 0 := by
    have h := weylCoinvariantTrace_weylCoinvariantAct_ofIdx b α (a : C)
    have ha_fix : weylCoinvariantAct H s (a : C) = (a : C) := a.2
    rw [ha_fix] at h
    have h2 : (2 : K) * weylCoinvariantTrace b (a : C) = 0 := by
      rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact (mul_eq_zero.mp h2).resolve_left (two_ne_zero : (2 : K) ≠ 0)
  let pair (a : Cs) : Module.Dual K Cs :=
    { toFun x := weylCoinvariantTrace b ((a : C) * (x : C) * ℓC)
      map_add' x y := by
        change weylCoinvariantTrace b ((a : C) * ((x : C) + y) * ℓC) = _
        rw [mul_add, add_mul, map_add]
      map_smul' r x := by
        change weylCoinvariantTrace b ((a : C) * (r • (x : C)) * ℓC) = _
        rw [mul_smul_comm, smul_mul_assoc, map_smul]; rfl }
  let Φ : Cs →ₗ[K] Module.Dual K Cs :=
    { toFun := pair
      map_add' a₁ a₂ := by
        ext x
        simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        change weylCoinvariantTrace b (((a₁ : C) + a₂) * x * ℓC) = _
        rw [add_mul, add_mul, map_add]
      map_smul' r a := by
        ext x
        simp only [pair, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
        change weylCoinvariantTrace b ((r • (a : C)) * x * ℓC) = _
        rw [smul_mul_assoc, smul_mul_assoc, map_smul]; rfl }
  have hΦ_inj : Function.Injective Φ := by
    intro a₁ a₂ hEq
    apply sub_eq_zero.mp
    let a := a₁ - a₂
    have ha0 : ∀ x : Cs, weylCoinvariantTrace b ((a : C) * x * ℓC) = 0 := fun x ↦ by
      have := LinearMap.congr_fun (sub_eq_zero.mpr hEq) x
      simpa [Φ, pair, a, sub_mul] using this
    have hzero : weylCoinvariantFrobeniusEquiv b (a : C) = 0 := by
      ext y
      obtain ⟨⟨y₁, y₂⟩, hy⟩ := (weylCoinvariantWallEquiv H α).symm.surjective y
      have hy_eq : y = (y₁ : C) * ℓC + y₂ := by
        rw [← hy, weylCoinvariantWallEquiv_symm_apply]
      rw [weylCoinvariantFrobeniusEquiv_apply, hy_eq, mul_add, map_add, ← mul_assoc, ha0 y₁,
        zero_add]
      exact htr_cs (a * y₂)
    apply Subtype.ext
    exact (weylCoinvariantFrobeniusEquiv b).injective (hzero.trans (map_zero _).symm)
  have _ : FiniteDimensional K Cs := by
    have _ : FiniteDimensional K C :=
      Module.finite_of_finrank_pos (by rw [finrank_weylCoinvariant]; exact Nat.card_pos)
    exact Module.Finite.of_injective Cs.val.toLinearMap Subtype.val_injective
  have hΦ_surj : Function.Surjective Φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := K) (V := Cs)).symm).mp hΦ_inj
  exact LinearEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩

@[simp]
theorem weylWallCoinvariantFrobeniusEquiv_apply (b : (IsKilling.rootSystem H).Base)
    (α : H.root) (a x : weylWallCoinvariant H α) :
    weylWallCoinvariantFrobeniusEquiv b α a x =
      weylCoinvariantTrace b ((a : weylCoinvariant H) * (x : weylCoinvariant H) *
        Ideal.Quotient.mk (weylHilbertIdeal H)
          ((2 : K)⁻¹ • ι K H ((IsKilling.rootSystem H).coroot α))) :=
  (rfl)

omit [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L] [LieAlgebra.IsKilling K L]
  [FiniteDimensional K L] in
/-- For any commutative Frobenius `K`-algebra `A` with trace `tr : A →ₗ[K] K` and non-degenerate
pairing `Φ : A ≃ₗ[K] Module.Dual K A` satisfying `Φ a b = tr (a * b)`, every `A`-module `V`
satisfies `dim_K Hom_A(V, A) = dim_K V`. -/
theorem finrank_hom_of_frobenius {A V : Type*} [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (tr : A →ₗ[K] K) (Φ : A ≃ₗ[K] Module.Dual K A) (hΦ : ∀ a b, Φ a b = tr (a * b)) :
    Module.finrank K (V →ₗ[A] A) = Module.finrank K V := by
  let mkDual (φ : Module.Dual K V) (x : V) : Module.Dual K A :=
    { toFun c := φ (c • x)
      map_add' c₁ c₂ := by rw [add_smul, map_add]
      map_smul' r c := by rw [smul_assoc, map_smul]; rfl }
  let e : (V →ₗ[A] A) ≃ₗ[K] Module.Dual K V :=
    { toFun f := tr.comp (f.restrictScalars K)
      invFun φ :=
        { toFun x := Φ.symm (mkDual φ x)
          map_add' x y := by
            apply Φ.injective
            rw [map_add, Φ.apply_symm_apply, Φ.apply_symm_apply, Φ.apply_symm_apply]
            ext c; simp [mkDual, smul_add]
          map_smul' c x := by
            apply Φ.injective
            rw [Φ.apply_symm_apply]
            ext d
            simp only [RingHom.id_apply, smul_eq_mul, hΦ]
            have hmul : (c * Φ.symm (mkDual φ x)) * d = Φ.symm (mkDual φ x) * (c * d) := by ring
            rw [hmul, ← hΦ, Φ.apply_symm_apply]
            change φ (d • (c • x)) = φ ((c * d) • x)
            rw [mul_comm, mul_smul] }
      left_inv f := by
        ext x
        apply Φ.injective
        change Φ (Φ.symm (mkDual (tr.comp (f.restrictScalars K)) x)) = Φ (f x)
        rw [Φ.apply_symm_apply]
        ext c
        simp only [mkDual, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
          LinearMap.restrictScalars_apply, hΦ, map_smul, smul_eq_mul, mul_comm]
      right_inv φ := by
        ext x
        change tr (Φ.symm (mkDual φ x)) = φ x
        rw [← mul_one (Φ.symm (mkDual φ x)), ← hΦ, Φ.apply_symm_apply]
        change φ ((1 : A) • x) = φ x
        rw [one_smul]
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp }
  rw [e.finrank_eq, Subspace.dual_finrank_eq]

/-- For any module `V` over `C = weylCoinvariant H`, `dim_K Hom_C(V, C) = dim_K V`. -/
theorem finrank_hom_weylCoinvariant (b : (IsKilling.rootSystem H).Base)
    {V : Type*} [AddCommGroup V] [Module K V] [Module (weylCoinvariant H) V]
    [IsScalarTower K (weylCoinvariant H) V] :
    Module.finrank K (V →ₗ[weylCoinvariant H] weylCoinvariant H) = Module.finrank K V :=
  finrank_hom_of_frobenius (weylCoinvariantTrace b) (weylCoinvariantFrobeniusEquiv b)
    (weylCoinvariantFrobeniusEquiv_apply b)

/-- For any module `V` over `C^s = weylWallCoinvariant H α`, `dim_K Hom_{C^s}(V, C^s) = dim_K V`. -/
theorem finrank_hom_weylWallCoinvariant (b : (IsKilling.rootSystem H).Base) (α : H.root)
    {V : Type*} [AddCommGroup V] [Module K V] [Module (weylWallCoinvariant H α) V]
    [IsScalarTower K (weylWallCoinvariant H α) V] :
    Module.finrank K (V →ₗ[weylWallCoinvariant H α] weylWallCoinvariant H α) =
      Module.finrank K V := by
  let Cs := weylWallCoinvariant H α
  let C := weylCoinvariant H
  let ℓC : C := Ideal.Quotient.mk (weylHilbertIdeal H)
    ((2 : K)⁻¹ • ι K H ((IsKilling.rootSystem H).coroot α))
  let trS : Cs →ₗ[K] K :=
    { toFun a := weylCoinvariantTrace b ((a : C) * ℓC)
      map_add' _ _ := by change weylCoinvariantTrace b ((_ + _) * ℓC) = _; rw [add_mul, map_add]
      map_smul' r a := by
        change weylCoinvariantTrace b ((r • (a : C)) * ℓC) = _
        rw [smul_mul_assoc, map_smul]; rfl }
  exact finrank_hom_of_frobenius trS (weylWallCoinvariantFrobeniusEquiv b α)
    (fun a x ↦ weylWallCoinvariantFrobeniusEquiv_apply b α a x)

end WallCoinvariant

end LieModule
