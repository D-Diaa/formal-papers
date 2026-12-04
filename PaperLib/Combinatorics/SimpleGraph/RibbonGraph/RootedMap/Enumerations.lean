module

public import PaperLib.Combinatorics.SimpleGraph.RibbonGraph.RootedMap.Basic

/-!
# Small-Edge Rooted Map Enumerations, Harer–Zagier Polygon Gluing, and Sharpness Counterexamples

This module establishes the small-edge enumerations, Harer–Zagier one-vertex polygon-gluing
reduction, and sharpness counterexamples for rooted orientable maps on `PaperLib.RibbonGraph` under
standard Lean axioms:

1. **One-vertex and one-face connectedness**
   (`PaperLib.RootedMap.isConnected_dartRibbonGraph_of_vertexCount_eq_one`,
   `PaperLib.RootedMap.isConnected_dartRibbonGraph_of_faceCount_eq_one`): for `n ≠ 0`, any dart
   rotation `σ` on `Fin (2 * n)` with `vertexCount = 1` or `faceCount = 1` defines a connected
   `PaperLib.RibbonGraph`.
2. **Harer–Zagier one-vertex polygon-gluing reduction** (`PaperLib.RootedMap.dartCycle`,
   `PaperLib.RootedMap.card_oneVertex_faceCount_eq_harerZagier`): defining the standard cyclic
   shift `dartCycle m : Perm (Fin m)` (`i ↦ (i + 1) % m`), for every `n ≥ 1` and `f : ℕ`,
   `Nat.card {σ // vertexCount = 1 ∧ faceCount = f} = (2 ^ (n - 1) * (n - 1)!) *`
   `Nat.card {m : PerfectMatching (Fin (2 * n)) // orbitCount (m.1 * dartCycle (2 * n)) = f}`.
3. **Exact small-edge rooted map counts**:
   - `T_0(0) = 1` and `T_{g+1}(0) = 0`;
   - `T_0(1) = 2` and `T_{g+1}(1) = 0` (`T_1(1) = 0`);
   - `T_0(2) = 9` and `T_1(2) = 1`;
   - `T_1(3) = 20`;
   - `T_2(4) = 21` (proved via the Harer–Zagier reduction at `n = 4, f = 1` and an explicit
     bijection between `PerfectMatching (Fin 8)` and `Fin 7 × Fin 5 × Fin 3` of cardinality `105`).
4. **Sharpness counterexamples**:
   - the disconnected `2`-edge map `dartRibbonGraph 2 1` (`V = 4, E = 2, F = 2, χ = 4, g = 0`)
     admits a non-identity root-preserving automorphism (`Equiv.swap 2 3`);
   - on `Fin 4`, the non-interleaved `4`-cycle `(0 1 2 3)` has `V = 1, F = 3, g = 0` and fails
     `IsCellularDartRotation 1 2`, whereas the interleaved `4`-cycle `(0 2 1 3)` has
     `V = 1, F = 1` and satisfies `IsCellularDartRotation 1 2`.

## Main definitions

* `PaperLib.RootedMap.dartCycle`: standard cyclic shift `i ↦ (i + 1) % m` on `Fin m`.
* `PaperLib.RootedMap.planarIsthmusRotation`, `PaperLib.RootedMap.planarLoopRotation`: `1`-edge
  spherical dart rotations.
* `PaperLib.RootedMap.disconnectedTwoEdgePointedAut`,
  `PaperLib.RootedMap.planarFourCycleRotation`, `PaperLib.RootedMap.torusTwoLoopRotation`:
  disconnected and `2`-loop bouquet sharpness witnesses.

## Main results

* `PaperLib.RootedMap.isConnected_dartRibbonGraph_of_vertexCount_eq_one`,
  `PaperLib.RootedMap.isConnected_dartRibbonGraph_of_faceCount_eq_one`: connectedness of
  `1`-vertex and `1`-face dart maps.
* `PaperLib.RootedMap.card_oneVertex_faceCount_eq_harerZagier`: Harer–Zagier polygon-gluing
  reduction.
* `PaperLib.RootedMap.rootedOrientableMapCount_zero_zero`,
  `PaperLib.RootedMap.rootedOrientableMapCount_succ_zero`,
  `PaperLib.RootedMap.rootedOrientableMapCount_zero_one`,
  `PaperLib.RootedMap.rootedOrientableMapCount_succ_one`,
  `PaperLib.RootedMap.rootedOrientableMapCount_one_one`,
  `PaperLib.RootedMap.rootedOrientableMapCount_zero_two`,
  `PaperLib.RootedMap.rootedOrientableMapCount_one_two`,
  `PaperLib.RootedMap.rootedOrientableMapCount_one_three`,
  `PaperLib.RootedMap.rootedOrientableMapCount_two_four`: exact rooted orientable map counts in
  low genera.
* `PaperLib.RootedMap.not_isConnected_dartRibbonGraph_two_one`,
  `PaperLib.RootedMap.disconnectedTwoEdgePointedAut_ne_refl`,
  `PaperLib.RootedMap.not_isCellularDartRotation_one_planarFourCycle`,
  `PaperLib.RootedMap.isCellularDartRotation_one_torusTwoLoop`: rooted-rigidity and genus
  sharpness counterexamples.

## Implementation notes

Bibliographic annotations are in
`annotations/PaperLib/Combinatorics/SimpleGraph/RibbonGraph/RootedMap/Enumerations.jsonl`.

## References

* J. Harer and D. Zagier, *The Euler characteristic of the moduli space of curves*, Invent. Math.
  **85** (1986), 457–485, `doi:10.1007/bf01390325`.
* T. R. S. Walsh and A. B. Lehman, *Counting rooted maps by genus. I*, J. Combin. Theory Ser. B
  **13** (1972), no. 3, 192–218, `doi:10.1016/0095-8956(72)90056-1`.
* T. R. S. Walsh and A. B. Lehman, *Counting rooted maps by genus II*, J. Combin. Theory Ser. B
  **13** (1972), no. 2, 122–141, `doi:10.1016/0095-8956(72)90049-4`.
* S. K. Lando and A. K. Zvonkin, *Graphs on Surfaces and Their Applications*, Encyclopaedia Math.
  Sci. **141**, Springer, 2004, `doi:10.1007/978-3-540-38361-1`.
* P. Flajolet and R. Sedgewick, *Analytic Combinatorics*, Cambridge Univ. Press, 2009,
  `doi:10.1017/cbo9780511801655`.
* R. P. Stanley, *Enumerative Combinatorics*, Cambridge Univ. Press, 1997,
  `doi:10.1017/cbo9780511805967`.
-/

public section

namespace PaperLib.RootedMap

open Equiv Equiv.Perm Finset TauCeti
open scoped Nat

/-! ### 1. Connectedness of One-Vertex/One-Face Maps and Harer–Zagier Polygon Gluing -/

section HarerZagier

/-- Any `n`-edge dart ribbon graph (`n ≠ 0`) with a single vertex (`vertexCount = 1`) is
connected. -/
theorem isConnected_dartRibbonGraph_of_vertexCount_eq_one {n : ℕ} (hn : n ≠ 0)
    {σ : Perm (Fin (2 * n))} (hv : (dartRibbonGraph n σ).vertexCount = 1) :
    (dartRibbonGraph n σ).IsConnected := by
  have hne : Nonempty (dartRibbonGraph n σ).D := by
    change Nonempty (Fin (2 * n))
    exact ⟨⟨0, by omega⟩⟩
  refine (RibbonGraph.isConnected_iff _).mpr ⟨hne, ⟨fun x y ↦ ?_⟩⟩
  rw [vertexCount_dartRibbonGraph, orbitCount_def, Nat.card_eq_one_iff_unique] at hv
  obtain ⟨hsub, _⟩ := hv
  have hsc : σ.SameCycle x y :=
    Quotient.exact (hsub.elim (Quotient.mk (SameCycle.setoid σ) x)
      (Quotient.mk (SameCycle.setoid σ) y))
  obtain ⟨k, rfl⟩ := hsc
  have hmem : σ ∈ (dartRibbonGraph n σ).monodromyGroup :=
    (dartRibbonGraph n σ).rot_mem_monodromyGroup
  exact ⟨⟨σ ^ k, zpow_mem hmem k⟩, rfl⟩

/-- Any `n`-edge dart ribbon graph (`n ≠ 0`) with a single face (`faceCount = 1`) is connected. -/
theorem isConnected_dartRibbonGraph_of_faceCount_eq_one {n : ℕ} (hn : n ≠ 0)
    {σ : Perm (Fin (2 * n))} (hf : (dartRibbonGraph n σ).faceCount = 1) :
    (dartRibbonGraph n σ).IsConnected := by
  have hdual_eq : dartRibbonGraph n (σ⁻¹ * dartEdgeInvolution n) = (dartRibbonGraph n σ).dual := by
    rw [← facePerm_dartRibbonGraph]
    rfl
  have hdual : (dartRibbonGraph n (σ⁻¹ * dartEdgeInvolution n)).vertexCount = 1 := by
    rw [hdual_eq, RibbonGraph.vertexCount_dual, hf]
  have hc := isConnected_dartRibbonGraph_of_vertexCount_eq_one hn hdual
  rwa [hdual_eq, RibbonGraph.isConnected_dual_iff] at hc

/-- Standard cyclic shift `i ↦ (i + 1) % m` on `Fin m`. -/
@[expose] def dartCycle (m : ℕ) : Perm (Fin m) where
  toFun i := ⟨(i.1 + 1) % m, Nat.mod_lt _ (Fin.pos i)⟩
  invFun i := ⟨(i.1 + (m - 1)) % m, Nat.mod_lt _ (Fin.pos i)⟩
  left_inv i := by
    ext
    dsimp
    have hi : i.1 < m := i.2
    rcases m with _ | m
    · exact Fin.elim0 i
    · have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      by_cases h : i.1 = m
      · rw [h]
        have hm1 : (m + 1) % (m + 1) = 0 := Nat.mod_self _
        rw [hm1, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m)]
      · have hlt : i.1 + 1 < m + 1 := by omega
        rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + m = i.1 + (m + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv i := by
    ext
    dsimp
    have hi : i.1 < m := i.2
    rcases m with _ | m
    · exact Fin.elim0 i
    · have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
      rw [hsub]
      by_cases h : i.1 = 0
      · rw [h, Nat.zero_add, Nat.mod_eq_of_lt (Nat.lt_succ_self m), Nat.mod_self]
      · have hsum : i.1 + m = (m + 1) + (i.1 - 1) := by omega
        have hlt : i.1 - 1 < m + 1 := by omega
        rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt,
          show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

lemma dartCycle_def (m : ℕ) (i : Fin m) :
    (dartCycle m i).1 = (i.1 + 1) % m := rfl

/-- `dartCycle m` agrees with `finRotate m`. -/
theorem dartCycle_eq_finRotate (m : ℕ) : dartCycle m = finRotate m := by
  ext i
  rcases m with _ | m
  · exact Fin.elim0 i
  · rw [dartCycle_def, coe_finRotate]
    by_cases hi : i = Fin.last m
    · simp [hi]
    · have hlt : i.1 < m := Fin.val_lt_last hi
      have hmod : (i.1 + 1) % (m + 1) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
      simp [hi, hmod]

@[simp]
theorem orbitCount_dartCycle {m : ℕ} (hm : 0 < m) : orbitCount (dartCycle m) = 1 := by
  rw [dartCycle_eq_finRotate, orbitCount_finRotate, ite_eq_right (Nat.ne_of_gt hm)]

private theorem dartCycle_pow_zero {m : ℕ} (hm : 0 < m) (k : Fin m) :
    ((dartCycle m) ^ (k : ℕ)) ⟨0, hm⟩ = k := by
  obtain ⟨k, hk⟩ := k
  induction k with
  | zero => simp
  | succ j ih =>
    have hj : j < m := by omega
    rw [pow_succ', Perm.mul_apply, ih hj]
    ext
    rw [dartCycle_def]
    simp [Nat.mod_eq_of_lt (by omega : j + 1 < m)]

private theorem exists_pow_eq_of_orbitCount_eq_one {m : ℕ} (hm : 0 < m)
    {σ : Perm (Fin m)} (h1 : orbitCount σ = 1) (y : Fin m) :
    ∃ k : Fin m, (σ ^ (k : ℕ)) ⟨0, hm⟩ = y := by
  have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  rw [orbitCount_def, Nat.card_eq_one_iff_unique] at h1
  have hsc : σ.SameCycle ⟨0, hm⟩ y :=
    Quotient.exact (h1.1.elim (Quotient.mk (SameCycle.setoid σ) ⟨0, hm⟩)
      (Quotient.mk (SameCycle.setoid σ) y))
  obtain ⟨z, hz⟩ := hsc
  let d := orderOf σ
  have hd : 0 < d := orderOf_pos σ
  let r : ℕ := Int.toNat (z % (d : ℤ))
  have hr_lt : r < d := by
    have hz0 : 0 ≤ z % (d : ℤ) := Int.emod_nonneg z (by positivity)
    have hz_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by positivity)
    omega
  have hzpow : (σ ^ (r : ℕ)) ⟨0, hm⟩ = y := by
    have hmod : (σ ^ (z % (d : ℤ))) = σ ^ z := by
      have hdz : (σ ^ (d : ℤ)) = 1 := by simp [d, pow_orderOf_eq_one]
      have hdiv : (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) = z := Int.mul_ediv_add_emod z (d : ℤ)
      conv_rhs => rw [← hdiv, zpow_add, zpow_mul, hdz, one_zpow, one_mul]
    have hr_cast : (r : ℤ) = z % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
    rw [← zpow_natCast, hr_cast, hmod]
    exact hz
  have hd_le : d ≤ m := by
    have hord_dvd : orderOf σ ∣ Nat.card (Fin m) := by
      have h1' : orbitCount σ = 1 := by
        rw [orbitCount_def, Nat.card_eq_one_iff_unique]
        exact h1
      have hparts := Perm.orbitCount_eq_card_parts_partition σ
      rw [h1', eq_comm, Multiset.card_eq_one] at hparts
      obtain ⟨p, hp⟩ := hparts
      have hsum := σ.partition.parts_sum
      rw [hp, Multiset.sum_singleton, Fintype.card_fin] at hsum
      rw [← Perm.lcm_parts_partition, hp, Multiset.lcm_singleton, normalize_eq, hsum, Nat.card_fin]
    simpa [Nat.card_fin] using Nat.le_of_dvd Nat.card_pos hord_dvd
  exact ⟨⟨r, lt_of_lt_of_le hr_lt hd_le⟩, hzpow⟩

private theorem conj_dartCycle_bijective {m : ℕ} (hm : 0 < m) :
    Function.Bijective (fun π : {π : Perm (Fin m) // π ⟨0, hm⟩ = ⟨0, hm⟩} ↦
      (⟨π.1 * dartCycle m * π.1⁻¹, by
        rw [orbitCount_conj, orbitCount_dartCycle hm]⟩ :
        {σ : Perm (Fin m) // orbitCount σ = 1})) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
    have hperm : π₁ * dartCycle m * π₁⁻¹ = π₂ * dartCycle m * π₂⁻¹ := congrArg Subtype.val heq
    refine Subtype.ext (Equiv.ext fun k ↦ ?_)
    have hpow1 : ((π₁ * dartCycle m * π₁⁻¹) ^ (k : ℕ)) ⟨0, hm⟩ = π₁ k := by
      rw [conj_pow, Perm.mul_apply, Perm.mul_apply,
        show π₁⁻¹ ⟨0, hm⟩ = ⟨0, hm⟩ from Perm.inv_eq_iff_eq.mpr hπ₁.symm,
        dartCycle_pow_zero hm k]
    have hpow2 : ((π₂ * dartCycle m * π₂⁻¹) ^ (k : ℕ)) ⟨0, hm⟩ = π₂ k := by
      rw [conj_pow, Perm.mul_apply, Perm.mul_apply,
        show π₂⁻¹ ⟨0, hm⟩ = ⟨0, hm⟩ from Perm.inv_eq_iff_eq.mpr hπ₂.symm,
        dartCycle_pow_zero hm k]
    rw [← hpow1, ← hpow2, hperm]
  · rintro ⟨σ, h1⟩
    let ψ : Fin m → Fin m := fun k ↦ (σ ^ (k : ℕ)) ⟨0, hm⟩
    have hsurj : Function.Surjective ψ := exists_pow_eq_of_orbitCount_eq_one hm h1
    have hinj : Function.Injective ψ := (Finite.injective_iff_surjective).mpr hsurj
    let π : Perm (Fin m) := Equiv.ofBijective ψ ⟨hinj, hsurj⟩
    have hπ0 : π ⟨0, hm⟩ = ⟨0, hm⟩ := rfl
    refine ⟨⟨π, hπ0⟩, Subtype.ext ?_⟩
    apply Equiv.ext
    intro y
    obtain ⟨k, rfl⟩ := hsurj y
    change (π * dartCycle m * π⁻¹) (π k) = σ (π k)
    have hpi_inv : π⁻¹ (π k) = k := π.symm_apply_apply k
    rw [Perm.mul_apply, Perm.mul_apply, hpi_inv]
    change ψ (dartCycle m k) = σ (ψ k)
    by_cases hk : k.1 + 1 < m
    · have hck : dartCycle m k = ⟨k.1 + 1, hk⟩ := by
        ext
        rw [dartCycle_def, Nat.mod_eq_of_lt hk]
      rw [hck]
      dsimp [ψ]
      rw [pow_succ', Perm.mul_apply]
    · have hk_eq : k.1 + 1 = m := by have := k.2; omega
      have hck : dartCycle m k = ⟨0, hm⟩ := by
        ext
        rw [dartCycle_def, hk_eq, Nat.mod_self]
      rw [hck]
      change ⟨0, hm⟩ = σ ((σ ^ (k : ℕ)) ⟨0, hm⟩)
      rw [← Perm.mul_apply, ← pow_succ', hk_eq]
      have hord : orderOf σ = m := by
        have h1' : orbitCount σ = 1 := h1
        have hle1 : m ≤ orderOf σ := by
          have := Perm.card_le_orderOf_mul_orbitCount σ
          rw [Nat.card_fin, h1', mul_one] at this
          exact this
        have hle2 : orderOf σ ≤ m := by
          have _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
          have hord_dvd : orderOf σ ∣ Nat.card (Fin m) := by
            have hparts := Perm.orbitCount_eq_card_parts_partition σ
            rw [h1', eq_comm, Multiset.card_eq_one] at hparts
            obtain ⟨p, hp⟩ := hparts
            have hsum := σ.partition.parts_sum
            rw [hp, Multiset.sum_singleton, Fintype.card_fin] at hsum
            rw [← Perm.lcm_parts_partition, hp, Multiset.lcm_singleton, normalize_eq, hsum,
              Nat.card_fin]
          simpa [Nat.card_fin] using Nat.le_of_dvd Nat.card_pos hord_dvd
        exact le_antisymm hle2 hle1
      have hpow_m : (σ ^ m) ⟨0, hm⟩ = ⟨0, hm⟩ := by
        have h1' : σ ^ orderOf σ = 1 := pow_orderOf_eq_one σ
        rw [hord] at h1'
        rw [h1', Perm.one_apply]
      exact hpow_m.symm

private theorem two_mul_pred_doubleFactorial_mul (n : ℕ) (hn : 0 < n) :
    (2 * n - 1).factorial =
      Nat.doubleFactorial (2 * n - 1) * (2 ^ (n - 1) * (n - 1).factorial) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1 + 1) - 1 = 2 * m + 3 := by omega
    have h2 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have h3 : (m + 1).succ - 1 = m + 1 := by omega
    have h4 : m.succ - 1 = m := by omega
    rw [h1, Nat.factorial_succ, show 2 * m + 2 = (2 * m + 1) + 1 by omega,
      Nat.factorial_succ]
    rw [h2, h4] at ih
    rw [ih, h3]
    have hdf : Nat.doubleFactorial (2 * m + 3) =
        (2 * m + 3) * Nat.doubleFactorial (2 * m + 1) :=
      Nat.doubleFactorial_add_one (2 * m + 2)
    rw [hdf, pow_succ, Nat.factorial_succ]
    ring

/-- **Harer–Zagier one-vertex polygon-gluing reduction**: for every `n ≥ 1` and `f : ℕ`, the
number of labeled `n`-edge dart rotations with `1` vertex and `f` faces equals
`2 ^ (n - 1) * (n - 1)!` times the number of perfect matchings `m` on `Fin (2 * n)` such that
`m.1 * dartCycle (2 * n)` has `f` cycles. -/
theorem card_oneVertex_faceCount_eq_harerZagier {n : ℕ} (hn : 0 < n) (f : ℕ) :
    Nat.card {σ : Perm (Fin (2 * n)) //
        (dartRibbonGraph n σ).vertexCount = 1 ∧ (dartRibbonGraph n σ).faceCount = f} =
      (2 ^ (n - 1) * (n - 1).factorial) *
        Nat.card {m : PerfectMatching (Fin (2 * n)) //
          orbitCount (m.1 * dartCycle (2 * n)) = f} := by
  classical
  let Sym0 := {π : Perm (Fin (2 * n)) // π ⟨0, by omega⟩ = ⟨0, by omega⟩}
  let _ : Fintype Sym0 := Fintype.ofFinite Sym0
  let _ : Fintype (PerfectMatching (Fin (2 * n))) := inferInstance
  let α₀ := dartEdgeInvolution n
  let Φ : Sym0 → PerfectMatching (Fin (2 * n)) := fun π ↦
    ⟨π.1⁻¹ * α₀ * π.1, PerfectMatching.isPerfectMatching_permCongr π.1.symm
      (isPerfectMatching_dartEdgeInvolution n)⟩
  have hfib_le : ∀ m : PerfectMatching (Fin (2 * n)),
      (univ.filter fun π : Sym0 ↦ Φ π = m).card ≤ 2 ^ (n - 1) * (n - 1).factorial := by
    intro m
    by_cases hne : (univ.filter fun π : Sym0 ↦ Φ π = m).Nonempty
    · obtain ⟨π₀, hπ₀⟩ := hne
      rw [mem_filter] at hπ₀
      have hinj : (univ.filter fun π : Sym0 ↦ Φ π = m).card ≤
          Fintype.card (RootedDartEdgeAut n) := by
        let e : (univ.filter fun π : Sym0 ↦ Φ π = m) → RootedDartEdgeAut n := fun π ↦
          ⟨π₀.1 * π.1.1⁻¹, ?_, ?_⟩
        · have hinj_e : Function.Injective e := by
            intro π₁ π₂ heq
            have hval : π₀.1 * π₁.1.1⁻¹ = π₀.1 * π₂.1.1⁻¹ := congrArg Subtype.val heq
            exact Subtype.ext (Subtype.ext (inv_injective (mul_left_cancel hval)))
          simpa only [Fintype.card_coe] using Fintype.card_le_of_injective e hinj_e
        · have hmem := (mem_filter.mp π.2).2
          have hm : Φ π.1 = Φ π₀ := hmem.trans hπ₀.2.symm
          have hpm := congrArg Subtype.val hm
          change π.1.1⁻¹ * α₀ * π.1.1 = π₀.1⁻¹ * α₀ * π₀.1 at hpm
          calc (π₀.1 * π.1.1⁻¹) * α₀
              = π₀.1 * (π.1.1⁻¹ * α₀ * π.1.1) * π.1.1⁻¹ := by simp [mul_assoc]
            _ = π₀.1 * (π₀.1⁻¹ * α₀ * π₀.1) * π.1.1⁻¹ := by rw [hpm]
            _ = α₀ * (π₀.1 * π.1.1⁻¹) := by simp [mul_assoc]
        · intro h2n
          rw [Perm.mul_apply]
          have h1 : π.1.1⁻¹ ⟨0, h2n⟩ = ⟨0, h2n⟩ :=
            Perm.inv_eq_iff_eq.mpr π.1.2.symm
          rw [h1]
          exact π₀.2
      rwa [card_rootedDartEdgeAut] at hinj
    · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
      exact Nat.zero_le _
  have hcard_Sym0 : Fintype.card Sym0 = (2 * n - 1).factorial := by
    have hbij : Fintype.card Sym0 = Fintype.card (Perm (Fin (2 * n - 1))) := by
      let hdim : (2 * n - 1) + 1 = 2 * n := by omega
      let e0 : Fin ((2 * n - 1) + 1) ≃ Fin (2 * n) := finCongr hdim
      let g : Perm (Fin (2 * n - 1)) → Sym0 := fun p ↦
        ⟨e0.permCongr (decomposeFin.symm (0, p)), by
          change (e0.permCongr (decomposeFin.symm (0, p))) ⟨0, by omega⟩ = ⟨0, by omega⟩
          have hz : e0 0 = ⟨0, by omega⟩ := rfl
          rw [← hz, Equiv.permCongr_apply, e0.symm_apply_apply, decomposeFin_symm_apply_zero]⟩
      refine (Fintype.card_of_bijective (f := g) ⟨?_, ?_⟩).symm
      · intro p₁ p₂ heq
        have h1 : decomposeFin.symm (0, p₁) = decomposeFin.symm (0, p₂) :=
          e0.permCongr.injective (congrArg Subtype.val heq)
        exact congrArg Prod.snd (decomposeFin.symm.injective h1)
      · rintro ⟨π, hπ⟩
        let π' : Perm (Fin ((2 * n - 1) + 1)) := e0.symm.permCongr π
        have hdec : (decomposeFin π').1 = 0 := by
          have := congrArg (fun τ : Perm _ ↦ τ 0) (decomposeFin.symm_apply_apply π')
          rw [decomposeFin_symm_apply_zero] at this
          have hπ'0 : π' 0 = 0 := by
            change e0.symm (π (e0 0)) = 0
            have hz : e0 0 = ⟨0, by omega⟩ := rfl
            rw [hz, hπ]
            rfl
          exact this.trans hπ'0
        refine ⟨(decomposeFin π').2, Subtype.ext ?_⟩
        change e0.permCongr (decomposeFin.symm (0, (decomposeFin π').2)) = π
        have hpair : ((decomposeFin π').1, (decomposeFin π').2) = decomposeFin π' := rfl
        rw [← hdec, hpair, decomposeFin.symm_apply_apply]
        ext i
        simp [π', Equiv.permCongr_apply]
    rw [hbij, Fintype.card_perm, Fintype.card_fin]
  have hcard_PM : Fintype.card (PerfectMatching (Fin (2 * n))) =
      Nat.doubleFactorial (2 * n - 1) :=
    card_perfectMatching (Fin (2 * n))
      (show Fintype.card (Fin (2 * n)) = 2 * n from Fintype.card_fin _)
  have hfib_eq : ∀ m : PerfectMatching (Fin (2 * n)),
      (univ.filter fun π : Sym0 ↦ Φ π = m).card = 2 ^ (n - 1) * (n - 1).factorial := by
    have hsum_all : ∑ m : PerfectMatching (Fin (2 * n)),
        (univ.filter fun π : Sym0 ↦ Φ π = m).card =
        ∑ _m : PerfectMatching (Fin (2 * n)), (2 ^ (n - 1) * (n - 1).factorial) := by
      calc ∑ m : PerfectMatching (Fin (2 * n)), (univ.filter fun π : Sym0 ↦ Φ π = m).card
          = (univ : Finset Sym0).card := by
            rw [← card_eq_sum_card_fiberwise (f := Φ) (fun _ _ ↦ mem_univ _)]
        _ = (2 * n - 1).factorial := by rw [card_univ, hcard_Sym0]
        _ = Nat.doubleFactorial (2 * n - 1) * (2 ^ (n - 1) * (n - 1).factorial) :=
            two_mul_pred_doubleFactorial_mul n hn
        _ = ∑ _m : PerfectMatching (Fin (2 * n)), (2 ^ (n - 1) * (n - 1).factorial) := by
            rw [sum_const, card_univ, hcard_PM, smul_eq_mul]
    intro m
    by_contra hne
    have hlt : (univ.filter fun π : Sym0 ↦ Φ π = m).card < 2 ^ (n - 1) * (n - 1).factorial :=
      lt_of_le_of_ne (hfib_le m) hne
    have hstrict := sum_lt_sum (fun x _ ↦ hfib_le x) ⟨m, mem_univ m, hlt⟩
    omega
  have hone : Nat.card {σ : Perm (Fin (2 * n)) //
        (dartRibbonGraph n σ).vertexCount = 1 ∧ (dartRibbonGraph n σ).faceCount = f} =
      Fintype.card {π : Sym0 // orbitCount ((Φ π).1 * dartCycle (2 * n)) = f} := by
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_congr ?_).symm
    let b := Equiv.ofBijective _ (conj_dartCycle_bijective (m := 2 * n) (by omega))
    refine Equiv.ofBijective (fun q ↦ ⟨(b q.1).1, ?_, ?_⟩) ⟨?_, ?_⟩
    · rw [vertexCount_dartRibbonGraph]
      exact (b q.1).2
    · rw [faceCount_dartRibbonGraph]
      change orbitCount (α₀ * (q.1.1 * dartCycle (2 * n) * q.1.1⁻¹)) = f
      have hconj : α₀ * (q.1.1 * dartCycle (2 * n) * q.1.1⁻¹) =
          q.1.1 * ((Φ q.1).1 * dartCycle (2 * n)) * q.1.1⁻¹ := by
        change α₀ * (q.1.1 * dartCycle (2 * n) * q.1.1⁻¹) =
          q.1.1 * (q.1.1⁻¹ * α₀ * q.1.1 * dartCycle (2 * n)) * q.1.1⁻¹
        simp [mul_assoc]
      rw [hconj, orbitCount_conj]
      exact q.2
    · rintro ⟨π₁, hπ₁⟩ ⟨π₂, hπ₂⟩ heq
      have hb1 : (b π₁).1 = (b π₂).1 :=
        congrArg (fun x : {σ : Perm (Fin (2 * n)) //
          (dartRibbonGraph n σ).vertexCount = 1 ∧ (dartRibbonGraph n σ).faceCount = f} ↦ x.1) heq
      exact Subtype.ext (b.injective (Subtype.ext hb1))
    · rintro ⟨σ, hv, hf⟩
      rw [vertexCount_dartRibbonGraph] at hv
      obtain ⟨π, hπ⟩ := b.surjective ⟨σ, hv⟩
      have hσ : π.1 * dartCycle (2 * n) * π.1⁻¹ = σ := congrArg Subtype.val hπ
      refine ⟨⟨π, ?_⟩, Subtype.ext hσ⟩
      rw [faceCount_dartRibbonGraph] at hf
      have hconj : α₀ * σ = π.1 * ((Φ π).1 * dartCycle (2 * n)) * π.1⁻¹ := by
        rw [← hσ]
        change α₀ * (π.1 * dartCycle (2 * n) * π.1⁻¹) =
          π.1 * (π.1⁻¹ * α₀ * π.1 * dartCycle (2 * n)) * π.1⁻¹
        simp [mul_assoc]
      rwa [hconj, orbitCount_conj] at hf
  rw [hone, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype]
  let S_m := univ.filter fun m : PerfectMatching (Fin (2 * n)) ↦
    orbitCount (m.1 * dartCycle (2 * n)) = f
  have hfib_sum : (univ.filter fun π : Sym0 ↦ orbitCount ((Φ π).1 * dartCycle (2 * n)) = f).card =
      ∑ m ∈ S_m, (univ.filter fun π : Sym0 ↦ Φ π = m).card := by
    let P_π := univ.filter fun π : Sym0 ↦ orbitCount ((Φ π).1 * dartCycle (2 * n)) = f
    change P_π.card = ∑ m ∈ S_m, (univ.filter fun π : Sym0 ↦ Φ π = m).card
    rw [card_eq_sum_card_fiberwise (f := fun π ↦ Φ π) (s := P_π) (t := S_m) fun π hπ ↦ by
      rw [mem_coe, mem_filter] at hπ ⊢
      exact ⟨mem_univ _, hπ.2⟩]
    refine sum_congr rfl fun m hm ↦ congrArg card ?_
    ext π
    simp only [P_π, S_m, mem_filter, mem_univ, true_and] at hm ⊢
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hm, h⟩⟩
  calc (univ.filter fun π : Sym0 ↦ orbitCount ((Φ π).1 * dartCycle (2 * n)) = f).card
      = ∑ m ∈ S_m, (univ.filter fun π : Sym0 ↦ Φ π = m).card := hfib_sum
    _ = ∑ _m ∈ S_m, (2 ^ (n - 1) * (n - 1).factorial) :=
        sum_congr rfl fun m _ ↦ hfib_eq m
    _ = (2 ^ (n - 1) * (n - 1).factorial) * S_m.card := by
        rw [sum_const, smul_eq_mul, mul_comm]

end HarerZagier

/-! ### 2. Exact Small-Edge Enumerations in Genera `0`, `1`, and `2` -/

section SmallEdgeEnumerations

/-- `T_0(0) = 1`: there is a unique edgeless rooted orientable map on the sphere. -/
@[simp]
theorem rootedOrientableMapCount_zero_zero : rootedOrientableMapCount 0 0 = 1 := by
  classical
  let _ : Fintype {σ : Perm (Fin (2 * 0)) // IsCellularDartRotation 0 0 σ} := Fintype.ofFinite _
  have h := rootedOrientableMapCount_mul_autCard_eq 0 0
  have hc : Nat.card {σ : Perm (Fin (2 * 0)) // IsCellularDartRotation 0 0 σ} = 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_eq_one_iff]
    exact ⟨⟨1, by simp⟩, fun ⟨_, _⟩ ↦ Subtype.ext (Equiv.ext fun x ↦ Fin.elim0 x)⟩
  rw [hc] at h
  simpa using h

/-- `T_{g + 1}(0) = 0`: no edgeless rooted orientable map has positive genus. -/
@[simp]
theorem rootedOrientableMapCount_succ_zero (g : ℕ) : rootedOrientableMapCount (g + 1) 0 = 0 :=
  rootedOrientableMapCount_eq_zero_of_lt_two_mul (by omega)

/-- `T_{g + 1}(1) = 0`: no 1-edge rooted orientable map has positive genus. -/
@[simp]
theorem rootedOrientableMapCount_succ_one (g : ℕ) : rootedOrientableMapCount (g + 1) 1 = 0 :=
  rootedOrientableMapCount_eq_zero_of_lt_two_mul (by omega)

/-- `T_1(1) = 0`: there are no 1-edge rooted orientable maps on the torus. -/
theorem rootedOrientableMapCount_one_one : rootedOrientableMapCount 1 1 = 0 :=
  rootedOrientableMapCount_succ_one 0

private lemma orbitCount_fin_eq_card_filter_min {m : ℕ} (τ : Perm (Fin m)) :
    orbitCount τ = (univ.filter fun x : Fin m ↦ ∀ k : Fin m, x ≤ (τ ^ (k : ℕ)) x).card := by
  classical
  have hmem : ∀ x : Fin m, ∀ z : ℤ, ∃ k : Fin m, (τ ^ (k : ℕ)) x = (τ ^ z) x := by
    intro x z
    let d := Function.minimalPeriod τ x
    have hd_pos : 0 < d := by
      have hcard := τ.ncard_setOf_sameCycle x
      dsimp only [d]
      rw [← hcard]
      exact (Set.ncard_pos (Set.toFinite _)).mpr ⟨x, SameCycle.refl τ x⟩
    have hpow_d : (τ ^ d) x = x := by
      simpa only [Perm.coe_pow] using Function.iterate_minimalPeriod (f := τ) (x := x)
    have hzpow_d : ∀ q : ℤ, (τ ^ (q * (d : ℤ))) x = x := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [add_mul, one_mul, zpow_add, Perm.mul_apply, zpow_natCast, hpow_d, ih]
      | pred k ih =>
        rw [sub_mul, one_mul, zpow_sub, Perm.mul_apply]
        have hneg : (τ ^ (d : ℤ))⁻¹ x = x := by
          rw [Perm.inv_eq_iff_eq, zpow_natCast, hpow_d]
        rw [hneg, ih]
    let r : ℕ := Int.toNat (z % (d : ℤ))
    have hr_lt : r < d := by
      have hz_lt : z % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos z (by positivity)
      omega
    have hd_le : d ≤ m := by
      have hcard := τ.ncard_setOf_sameCycle x
      dsimp only [d]
      rw [← hcard]
      have hsub := Set.ncard_le_ncard (Set.subset_univ {y | τ.SameCycle x y}) (Set.toFinite _)
      simpa only [Set.ncard_univ, Nat.card_fin] using hsub
    refine ⟨⟨r, lt_of_lt_of_le hr_lt hd_le⟩, ?_⟩
    have hdiv : (d : ℤ) * (z / (d : ℤ)) + z % (d : ℤ) = z := Int.mul_ediv_add_emod z (d : ℤ)
    have hr_cast : (r : ℤ) = z % (d : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg z (by positivity))
    conv_rhs => rw [← hdiv, add_comm, zpow_add, Perm.mul_apply, mul_comm, hzpow_d,
      ← hr_cast, zpow_natCast]
  let S : Finset (Fin m) := univ.filter fun x : Fin m ↦ ∀ k : Fin m, x ≤ (τ ^ (k : ℕ)) x
  let orb (x : Fin m) : Finset (Fin m) := univ.image fun k : Fin m ↦ (τ ^ (k : ℕ)) x
  have horb_ne (x : Fin m) : (orb x).Nonempty :=
    ⟨x, mem_image.mpr ⟨⟨0, x.pos⟩, mem_univ _, by simp⟩⟩
  have hbij : Quotient (SameCycle.setoid τ) ≃ S := by
    refine Equiv.ofBijective
      (fun q ↦ ⟨Quotient.liftOn q (fun x ↦ (orb x).min' (horb_ne x)) (fun x y hxy ↦ ?_), ?_⟩)
      ⟨?_, ?_⟩
    · have himg : orb x = orb y := by
        ext w
        simp only [orb, mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨k, rfl⟩
          have hsc : τ.SameCycle y ((τ ^ (k : ℕ)) x) :=
            hxy.symm.trans ⟨(k : ℤ), by simp⟩
          obtain ⟨z, hz⟩ := hsc
          obtain ⟨k', hk'⟩ := hmem y z
          exact ⟨k', hk'.trans hz⟩
        · rintro ⟨k, rfl⟩
          have hsc : τ.SameCycle x ((τ ^ (k : ℕ)) y) :=
            hxy.trans ⟨(k : ℤ), by simp⟩
          obtain ⟨z, hz⟩ := hsc
          obtain ⟨k', hk'⟩ := hmem x z
          exact ⟨k', hk'.trans hz⟩
      congr 1
    · induction q using Quotient.inductionOn with
      | _ x =>
        rw [mem_filter]
        refine ⟨mem_univ _, fun k ↦ ?_⟩
        have hmin_mem : (orb x).min' (horb_ne x) ∈ orb x := Finset.min'_mem (orb x) (horb_ne x)
        rw [mem_image] at hmin_mem
        rcases hmin_mem with ⟨j, _, hj⟩
        have hpow_mem : (τ ^ (k : ℕ)) ((orb x).min' (horb_ne x)) ∈ orb x := by
          rw [← hj, ← Perm.mul_apply, ← pow_add]
          obtain ⟨r, hr⟩ := hmem x (((k : ℕ) + (j : ℕ) : ℕ) : ℤ)
          rw [mem_image]
          refine ⟨r, mem_univ r, ?_⟩
          simpa only [zpow_natCast] using hr
        exact Finset.min'_le (orb x) _ hpow_mem
    · intro q₁ q₂ heq
      induction q₁ using Quotient.inductionOn with
      | _ x =>
        induction q₂ using Quotient.inductionOn with
        | _ y =>
          have hv : (orb x).min' (horb_ne x) = (orb y).min' (horb_ne y) :=
            congrArg Subtype.val heq
          have hx_mem : (orb x).min' (horb_ne x) ∈ orb x := Finset.min'_mem (orb x) (horb_ne x)
          have hy_mem : (orb y).min' (horb_ne y) ∈ orb y := Finset.min'_mem (orb y) (horb_ne y)
          rw [mem_image] at hx_mem hy_mem
          rcases hx_mem with ⟨kx, _, hkx⟩
          rcases hy_mem with ⟨ky, _, hky⟩
          have h1 : τ.SameCycle x ((orb x).min' (horb_ne x)) := ⟨(kx : ℤ), by simp [hkx]⟩
          have h2 : τ.SameCycle y ((orb y).min' (horb_ne y)) := ⟨(ky : ℤ), by simp [hky]⟩
          rw [hv] at h1
          exact Quotient.sound (h1.trans h2.symm)
    · rintro ⟨x, hx⟩
      rw [mem_filter] at hx
      refine ⟨Quotient.mk (SameCycle.setoid τ) x, Subtype.ext ?_⟩
      change (orb x).min' (horb_ne x) = x
      refine le_antisymm
        (Finset.min'_le (orb x) x (mem_image.mpr ⟨⟨0, x.pos⟩, mem_univ _, by simp⟩)) ?_
      refine Finset.le_min' (orb x) (horb_ne x) x fun y hy ↦ ?_
      rw [mem_image] at hy
      rcases hy with ⟨k, _, rfl⟩
      exact hx.2 k
  rw [orbitCount_def, Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_coe]

private lemma orbitCount_fin2 (τ : Perm (Fin 2)) :
    orbitCount τ = (univ.filter fun x : Fin 2 ↦ x ≤ τ x).card := by
  rw [orbitCount_fin_eq_card_filter_min]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h ↦ h 1, fun h k ↦ by fin_cases k <;> simp [h]⟩

/-- The trivial rotation `1` on `Fin 2`, modeling the 1-edge spherical isthmus. -/
@[expose] def planarIsthmusRotation : Perm (Fin (2 * 1)) := 1

/-- The swap rotation `(0 1)` on `Fin 2`, modeling the 1-edge spherical loop. -/
@[expose] def planarLoopRotation : Perm (Fin (2 * 1)) := Equiv.swap 0 1

theorem vertexCount_planarIsthmusRotation :
    (dartRibbonGraph 1 planarIsthmusRotation).vertexCount = 2 := by
  rw [vertexCount_dartRibbonGraph, orbitCount_fin2]
  decide

theorem faceCount_planarIsthmusRotation :
    (dartRibbonGraph 1 planarIsthmusRotation).faceCount = 1 := by
  rw [faceCount_dartRibbonGraph, orbitCount_fin2]
  decide

theorem vertexCount_planarLoopRotation :
    (dartRibbonGraph 1 planarLoopRotation).vertexCount = 1 := by
  rw [vertexCount_dartRibbonGraph, orbitCount_fin2]
  decide

theorem faceCount_planarLoopRotation :
    (dartRibbonGraph 1 planarLoopRotation).faceCount = 2 := by
  rw [faceCount_dartRibbonGraph, orbitCount_fin2]
  decide

/-- `T_0(1) = 2`: there are exactly `2` rooted orientable maps with `1` edge on the sphere. -/
@[simp]
theorem rootedOrientableMapCount_zero_one : rootedOrientableMapCount 0 1 = 2 := by
  classical
  let _ : DecidablePred (IsCellularDartRotation 0 1) := Classical.decPred _
  let _ : Fintype {σ : Perm (Fin (2 * 1)) // IsCellularDartRotation 0 1 σ} := Fintype.ofFinite _
  have h := rootedOrientableMapCount_mul_autCard_eq 0 1
  have hall : ∀ σ : Perm (Fin (2 * 1)), IsCellularDartRotation 0 1 σ := fun σ ↦ by
    rcases (show σ = planarIsthmusRotation ∨ σ = planarLoopRotation by revert σ; decide) with
      rfl | rfl
    · refine (isCellularDartRotation_succ_iff 0 0 _).mpr
        ⟨isConnected_dartRibbonGraph_of_faceCount_eq_one one_ne_zero
          faceCount_planarIsthmusRotation, ?_⟩
      change (dartRibbonGraph 1 planarIsthmusRotation).vertexCount +
          (dartRibbonGraph 1 planarIsthmusRotation).faceCount + 2 * 0 = 1 + 2
      rw [vertexCount_planarIsthmusRotation, faceCount_planarIsthmusRotation]
    · refine (isCellularDartRotation_succ_iff 0 0 _).mpr
        ⟨isConnected_dartRibbonGraph_of_vertexCount_eq_one one_ne_zero
          vertexCount_planarLoopRotation, ?_⟩
      change (dartRibbonGraph 1 planarLoopRotation).vertexCount +
          (dartRibbonGraph 1 planarLoopRotation).faceCount + 2 * 0 = 1 + 2
      rw [vertexCount_planarLoopRotation, faceCount_planarLoopRotation]
  have hc : Nat.card {σ : Perm (Fin (2 * 1)) // IsCellularDartRotation 0 1 σ} = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      filter_true_of_mem (fun σ _ ↦ hall σ), card_univ, Fintype.card_perm, Fintype.card_fin]
    rfl
  rw [hc] at h
  simpa using h

private def apply4 (t0 t1 t2 t3 x : Fin 4) : Fin 4 :=
  match x.1 with | 0 => t0 | 1 => t1 | 2 => t2 | _ => t3

private lemma apply4_perm (τ : Perm (Fin 4)) (x : Fin 4) :
    apply4 (τ 0) (τ 1) (τ 2) (τ 3) x = τ x := by
  fin_cases x <;> rfl

private def isCycleMin4 (t0 t1 t2 t3 x : Fin 4) : Bool :=
  let x1 := apply4 t0 t1 t2 t3 x
  let x2 := apply4 t0 t1 t2 t3 x1
  let x3 := apply4 t0 t1 t2 t3 x2
  decide (x ≤ x1 ∧ x ≤ x2 ∧ x ≤ x3)

private def orbitCount4 (τ : Perm (Fin 4)) : ℕ :=
  let t0 := τ 0; let t1 := τ 1; let t2 := τ 2; let t3 := τ 3
  (if isCycleMin4 t0 t1 t2 t3 0 then 1 else 0) +
    (if isCycleMin4 t0 t1 t2 t3 1 then 1 else 0) +
    (if isCycleMin4 t0 t1 t2 t3 2 then 1 else 0) +
    (if isCycleMin4 t0 t1 t2 t3 3 then 1 else 0)

private lemma orbitCount4_eq_orbitCount (τ : Perm (Fin 4)) : orbitCount4 τ = orbitCount τ := by
  rw [orbitCount_fin_eq_card_filter_min, card_filter, Fin.sum_univ_four]
  have hmin : ∀ x : Fin 4, isCycleMin4 (τ 0) (τ 1) (τ 2) (τ 3) x = true ↔
      ∀ k : Fin 4, x ≤ (τ ^ (k : ℕ)) x := fun x ↦ by
    simp only [isCycleMin4, apply4_perm, decide_eq_true_eq]
    refine ⟨fun ⟨h1, h2, h3⟩ ⟨k, hk⟩ ↦ ?_, fun h ↦
      ⟨by simpa using h 1, by simpa [pow_succ', Perm.mul_apply] using h 2,
        by simpa [pow_succ', Perm.mul_apply] using h 3⟩⟩
    match k with
    | 0 => simp
    | 1 => simpa using h1
    | 2 => simpa [pow_succ', Perm.mul_apply] using h2
    | 3 => simpa [pow_succ', Perm.mul_apply] using h3
  simp only [orbitCount4, ← hmin]

private lemma isConnected_dartRibbonGraph_two_iff (σ : Perm (Fin 4)) :
    (dartRibbonGraph 2 σ).IsConnected ↔ 2 ≤ (σ 0).1 ∨ 2 ≤ (σ 1).1 := by
  let M : RibbonGraph :=
    { D := Fin 4
      fintypeD := inferInstance
      decidableEqD := inferInstance
      rot := σ
      edgeRev := dartEdgeInvolution 2
      isPerfectMatching_edgeRev := isPerfectMatching_dartEdgeInvolution 2 }
  change M.IsConnected ↔ _
  constructor
  · intro hconn
    by_contra hlt
    push Not at hlt
    obtain ⟨g, hg⟩ := ((RibbonGraph.isConnected_iff M).mp hconn).2.exists_smul_eq
      (0 : Fin 4) (2 : Fin 4)
    have hmem : (g.1 : Perm (Fin 4)) ∈ Subgroup.closure {σ, dartEdgeInvolution 2} := by
      have hg' : g.1 ∈ M.monodromyGroup := g.2
      exact (M.monodromyGroup_def) ▸ hg'
    have hinv : ∀ x : Fin 4, ((g.1 : Perm (Fin 4)) x).1 < 2 ↔ x.1 < 2 := by
      refine Subgroup.closure_induction
        (p := fun (τ : Perm (Fin 4)) _ ↦ ∀ x : Fin 4, (τ x).1 < 2 ↔ x.1 < 2)
        (fun τ hτ x ↦ ?_) (fun _ ↦ Iff.rfl)
        (fun τ₁ τ₂ _ _ h₁ h₂ x ↦ (h₁ (τ₂ x)).trans (h₂ x))
        (fun τ _ hτ x ↦ ?_)
        hmem
      · rcases hτ with hτ | hτ
        · rw [hτ]
          fin_cases x <;> dsimp
          · simp [hlt.1]
          · simp [hlt.2]
          · constructor <;> intro h0
            · exfalso
              have h01 : (σ 2).1 = 0 ∨ (σ 2).1 = 1 := by omega
              have h0s : (σ 0).1 = 0 ∨ (σ 0).1 = 1 := by omega
              have h1s : (σ 1).1 = 0 ∨ (σ 1).1 = 1 := by omega
              rcases h0s with q | q <;> rcases h1s with r | r <;> rcases h01 with s | s
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (r.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (r.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
            · omega
          · constructor <;> intro h0
            · exfalso
              have h01 : (σ 3).1 = 0 ∨ (σ 3).1 = 1 := by omega
              have h0s : (σ 0).1 = 0 ∨ (σ 0).1 = 1 := by omega
              have h1s : (σ 1).1 = 0 ∨ (σ 1).1 = 1 := by omega
              rcases h0s with q | q <;> rcases h1s with r | r <;> rcases h01 with s | s
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (r.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (r.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans s.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
              · exact absurd (σ.injective (Fin.ext (q.trans r.symm))) (by decide)
            · omega
        · rw [hτ]
          fin_cases x <;> decide
      · have hτ' : ((τ (τ⁻¹ x)).1 < 2 ↔ (τ⁻¹ x).1 < 2) := hτ (τ⁻¹ x)
        have htr : τ (τ⁻¹ x) = x := by
          change τ (τ.symm x) = x
          exact τ.apply_symm_apply x
        rw [htr] at hτ'
        exact hτ'.symm
    have h0 : ((g.1 : Perm (Fin 4)) 0).1 < 2 := (hinv 0).mpr (by decide)
    have h2 : (g.1 : Perm (Fin 4)) 0 = 2 := hg
    rw [h2] at h0
    omega
  · intro hge
    refine (RibbonGraph.isConnected_iff M).mpr ⟨⟨0⟩, ⟨fun x y ↦ ?_⟩⟩
    have hsame_e : ∀ a b : Fin 4,
        (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) →
        ∃ m : M.monodromyGroup, (m.1 : Perm (Fin 4)) a = b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩,
          by change dartEdgeInvolution 2 (0 : Fin 4) = (1 : Fin 4); decide⟩
      · exact ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩,
          by change dartEdgeInvolution 2 (1 : Fin 4) = (0 : Fin 4); decide⟩
      · exact ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩,
          by change dartEdgeInvolution 2 (2 : Fin 4) = (3 : Fin 4); decide⟩
      · exact ⟨⟨M.edgeRev, M.edgeRev_mem_monodromyGroup⟩,
          by change dartEdgeInvolution 2 (3 : Fin 4) = (2 : Fin 4); decide⟩
    have hconn02 : ∃ m : M.monodromyGroup, (m.1 : Perm (Fin 4)) 0 = 2 := by
      rcases hge with h | h
      · rcases (show σ 0 = 2 ∨ σ 0 = 3 by omega) with heq | heq
        · exact ⟨⟨M.rot, M.rot_mem_monodromyGroup⟩, heq⟩
        · refine ⟨⟨M.edgeRev * M.rot,
            mul_mem M.edgeRev_mem_monodromyGroup M.rot_mem_monodromyGroup⟩, ?_⟩
          change dartEdgeInvolution 2 (σ 0) = 2
          rw [heq]; decide
      · rcases (show σ 1 = 2 ∨ σ 1 = 3 by omega) with heq | heq
        · refine ⟨⟨M.rot * M.edgeRev,
            mul_mem M.rot_mem_monodromyGroup M.edgeRev_mem_monodromyGroup⟩, ?_⟩
          change σ (dartEdgeInvolution 2 (0 : Fin 4)) = 2
          rw [show dartEdgeInvolution 2 (0 : Fin 4) = (1 : Fin 4) by decide, heq]
        · refine ⟨⟨M.edgeRev * M.rot * M.edgeRev,
            mul_mem (mul_mem M.edgeRev_mem_monodromyGroup M.rot_mem_monodromyGroup)
              M.edgeRev_mem_monodromyGroup⟩, ?_⟩
          change dartEdgeInvolution 2 (σ (dartEdgeInvolution 2 (0 : Fin 4))) = 2
          rw [show dartEdgeInvolution 2 (0 : Fin 4) = (1 : Fin 4) by decide, heq]; decide
    have hreach0 : ∀ z : Fin 4, ∃ m : M.monodromyGroup, (m.1 : Perm (Fin 4)) 0 = z := by
      obtain ⟨m02, hm02⟩ := hconn02
      intro z
      fin_cases z
      · exact ⟨1, rfl⟩
      · exact hsame_e 0 1 (Or.inl ⟨rfl, rfl⟩)
      · exact ⟨m02, hm02⟩
      · obtain ⟨m23, hm23⟩ := hsame_e 2 3 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        exact ⟨m23 * m02, by
          change (m23.1 : Perm (Fin 4)) ((m02.1 : Perm (Fin 4)) 0) = 3
          rw [hm02, hm23]⟩
    obtain ⟨mx, hmx⟩ := hreach0 x
    obtain ⟨my, hmy⟩ := hreach0 y
    refine ⟨my * mx⁻¹, ?_⟩
    change (my.1 : Perm (Fin 4)) ((mx.1⁻¹ : Perm (Fin 4)) x) = y
    have hmx' : (mx.1⁻¹ : Perm (Fin 4)) x = 0 := Perm.inv_eq_iff_eq.mpr hmx.symm
    rw [hmx', hmy]

private def isCellDartRot2b (g : ℕ) (σ : Perm (Fin 4)) : Bool :=
  decide ((2 ≤ (σ 0).1 ∨ 2 ≤ (σ 1).1) ∧
    orbitCount4 σ + orbitCount4 (dartEdgeInvolution 2 * σ) + 2 * g = 4)

private lemma isCellDartRot2b_eq_true_iff (g : ℕ) (σ : Perm (Fin 4)) :
    isCellDartRot2b g σ = true ↔ IsCellularDartRotation g 2 σ := by
  simp only [isCellDartRot2b, decide_eq_true_eq, ← isConnected_dartRibbonGraph_two_iff,
    orbitCount4_eq_orbitCount, isCellularDartRotation_succ_iff, vertexCount_dartRibbonGraph,
    faceCount_dartRibbonGraph]

private theorem card_isCellularDartRotation_zero_two :
    Nat.card {σ : Perm (Fin 4) // IsCellularDartRotation 0 2 σ} = 18 := by
  classical
  have hbij : {σ : Perm (Fin 4) // IsCellularDartRotation 0 2 σ} ≃
      {σ : Perm (Fin 4) // isCellDartRot2b 0 σ = true} :=
    Equiv.subtypeEquivRight fun σ ↦ (isCellDartRot2b_eq_true_iff 0 σ).symm
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- `T_0(2) = 9`: there are exactly `9` rooted orientable maps with `2` edges on the sphere. -/
@[simp]
theorem rootedOrientableMapCount_zero_two : rootedOrientableMapCount 0 2 = 9 := by
  have h := rootedOrientableMapCount_mul_autCard_eq 0 2
  rw [card_isCellularDartRotation_zero_two] at h
  have hpow : 2 ^ (2 - 1) * (2 - 1).factorial = 2 := by norm_num
  rw [hpow] at h
  omega

private theorem card_isCellularDartRotation_one_two :
    Nat.card {σ : Perm (Fin 4) // IsCellularDartRotation 1 2 σ} = 2 := by
  classical
  have hbij : {σ : Perm (Fin 4) // IsCellularDartRotation 1 2 σ} ≃
      {σ : Perm (Fin 4) // isCellDartRot2b 1 σ = true} :=
    Equiv.subtypeEquivRight fun σ ↦ (isCellDartRot2b_eq_true_iff 1 σ).symm
  rw [Nat.card_congr hbij, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

/-- `T_1(2) = 1`: there is a unique rooted orientable map with `2` edges on the torus. -/
@[simp]
theorem rootedOrientableMapCount_one_two : rootedOrientableMapCount 1 2 = 1 := by
  have h := rootedOrientableMapCount_mul_autCard_eq 1 2
  rw [card_isCellularDartRotation_one_two] at h
  have hpow : 2 ^ (2 - 1) * (2 - 1).factorial = 2 := by norm_num
  rw [hpow] at h
  omega

private def apply6 (t0 t1 t2 t3 t4 t5 x : Fin 6) : Fin 6 :=
  match x.1 with | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3 | 4 => t4 | _ => t5

private lemma apply6_perm (τ : Perm (Fin 6)) (x : Fin 6) :
    apply6 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) x = τ x := by
  fin_cases x <;> rfl

private def isCycleMin6 (t0 t1 t2 t3 t4 t5 x : Fin 6) : Bool :=
  let x1 := apply6 t0 t1 t2 t3 t4 t5 x
  let x2 := apply6 t0 t1 t2 t3 t4 t5 x1
  let x3 := apply6 t0 t1 t2 t3 t4 t5 x2
  let x4 := apply6 t0 t1 t2 t3 t4 t5 x3
  let x5 := apply6 t0 t1 t2 t3 t4 t5 x4
  decide (x ≤ x1 ∧ x ≤ x2 ∧ x ≤ x3 ∧ x ≤ x4 ∧ x ≤ x5)

private def orbitCount6Tuple (t0 t1 t2 t3 t4 t5 : Fin 6) : ℕ :=
  (if isCycleMin6 t0 t1 t2 t3 t4 t5 0 then 1 else 0) +
    (if isCycleMin6 t0 t1 t2 t3 t4 t5 1 then 1 else 0) +
    (if isCycleMin6 t0 t1 t2 t3 t4 t5 2 then 1 else 0) +
    (if isCycleMin6 t0 t1 t2 t3 t4 t5 3 then 1 else 0) +
    (if isCycleMin6 t0 t1 t2 t3 t4 t5 4 then 1 else 0) +
    (if isCycleMin6 t0 t1 t2 t3 t4 t5 5 then 1 else 0)

private lemma orbitCount6Tuple_eq_orbitCount (τ : Perm (Fin 6)) :
    orbitCount6Tuple (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) = orbitCount τ := by
  rw [orbitCount_fin_eq_card_filter_min, card_filter, Fin.sum_univ_six]
  have hmin : ∀ x : Fin 6, isCycleMin6 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) x = true ↔
      ∀ k : Fin 6, x ≤ (τ ^ (k : ℕ)) x := fun x ↦ by
    simp only [isCycleMin6, apply6_perm, decide_eq_true_eq]
    refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ⟨k, hk⟩ ↦ ?_, fun h ↦
      ⟨by simpa using h 1, by simpa [pow_succ', Perm.mul_apply] using h 2,
        by simpa [pow_succ', Perm.mul_apply] using h 3,
        by simpa [pow_succ', Perm.mul_apply] using h 4,
        by simpa [pow_succ', Perm.mul_apply] using h 5⟩⟩
    match k with
    | 0 => simp
    | 1 => simpa using h1
    | 2 => simpa [pow_succ', Perm.mul_apply] using h2
    | 3 => simpa [pow_succ', Perm.mul_apply] using h3
    | 4 => simpa [pow_succ', Perm.mul_apply] using h4
    | 5 => simpa [pow_succ', Perm.mul_apply] using h5
  simp only [orbitCount6Tuple, ← hmin]

private def all6 (P : Fin 6 → Bool) : Bool :=
  P 0 && P 1 && P 2 && P 3 && P 4 && P 5

private lemma all6_eq_true {P : Fin 6 → Bool} : all6 P = true ↔ ∀ x : Fin 6, P x = true := by
  simp only [all6, Bool.and_eq_true]
  refine ⟨fun ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ x ↦ ?_,
    fun h ↦ ⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩⟩
  fin_cases x <;> assumption

private def pm6Fun (a : Fin 5) (b : Fin 3) (x : Fin 6) : Fin 6 :=
  let i1 : Fin 6 := a.succ
  let s1 : List (Fin 6) := ([1, 2, 3, 4, 5] : List (Fin 6)).filter fun y ↦ y ≠ i1
  let j0 := s1.headD 0
  let j1 := (s1.drop (b.1 + 1)).headD 0
  let s2 : List (Fin 6) := s1.filter fun y ↦ y ≠ j0 ∧ y ≠ j1
  let k0 := s2.headD 0
  let k1 := (s2.drop 1).headD 0
  if x = 0 then i1
  else if x = i1 then 0
  else if x = j0 then j1
  else if x = j1 then j0
  else if x = k0 then k1
  else k0

private lemma pm6Fun_invol (p : Fin 5 × Fin 3) :
    Function.Involutive (pm6Fun p.1 p.2) := by
  have hall : ∀ q : Fin 5 × Fin 3,
      all6 (fun x ↦ decide (pm6Fun q.1 q.2 (pm6Fun q.1 q.2 x) = x)) = true := by
    decide
  exact fun x ↦ decide_eq_true_eq.mp (all6_eq_true.mp (hall p) x)

private lemma pm6Fun_ne (p : Fin 5 × Fin 3) (x : Fin 6) : pm6Fun p.1 p.2 x ≠ x := by
  have hall : ∀ q : Fin 5 × Fin 3,
      all6 (fun y ↦ decide (pm6Fun q.1 q.2 y ≠ y)) = true := by
    decide
  exact decide_eq_true_eq.mp (all6_eq_true.mp (hall p) x)

private def pm6Matching (p : Fin 5 × Fin 3) : PerfectMatching (Fin 6) :=
  PerfectMatching.ofInvolutive (pm6Fun_invol p) (pm6Fun_ne p)

private def pm6Decode (f : Fin 6 → Fin 6) : Fin 5 × Fin 3 :=
  let i1 := f 0
  let a : Fin 5 := ⟨(i1.1 - 1) % 5, Nat.mod_lt _ (by decide)⟩
  let s1 : List (Fin 6) := ([1, 2, 3, 4, 5] : List (Fin 6)).filter fun y ↦ y ≠ i1
  let j0 := s1.headD 0
  let b : Fin 3 := ⟨(s1.tail.idxOf (f j0)) % 3, Nat.mod_lt _ (by decide)⟩
  (a, b)

private lemma pm6Decode_pm6Fun (p : Fin 5 × Fin 3) :
    pm6Decode (pm6Fun p.1 p.2) = p := by
  revert p
  decide

private lemma card_perfectMatching6_twoFaces :
    Nat.card {m : PerfectMatching (Fin 6) // orbitCount (m.1 * dartCycle 6) = 2} = 10 := by
  classical
  let isTwoFace : Fin 5 × Fin 3 → Bool := fun p ↦
    let f := pm6Fun p.1 p.2
    let τ (x : Fin 6) := f (dartCycle 6 x)
    decide (orbitCount6Tuple (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) = 2)
  have hcount : (univ.filter fun p : Fin 5 × Fin 3 ↦ isTwoFace p = true).card = 10 := by
    decide
  have hinj : Function.Injective pm6Matching := by
    intro p q hpq
    have hfun : pm6Fun p.1 p.2 = pm6Fun q.1 q.2 := by
      ext x
      exact congrArg Fin.val
        (by simpa [pm6Matching] using congrArg (fun m : PerfectMatching _ ↦ m.1 x) hpq)
    simpa [pm6Decode_pm6Fun] using congrArg pm6Decode hfun
  have hcard15 : Fintype.card (PerfectMatching (Fin 6)) = 15 := by
    rw [card_perfectMatching (Fin 6) (show Fintype.card (Fin 6) = 2 * 3 from rfl)]
    decide
  have hbij : Function.Bijective pm6Matching :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hcard15]⟩
  let e := Equiv.ofBijective pm6Matching hbij
  have heq_f : ∀ p : Fin 5 × Fin 3,
      isTwoFace p = true ↔ orbitCount ((e p).1 * dartCycle 6) = 2 := fun p ↦ by
    rw [← orbitCount6Tuple_eq_orbitCount ((e p).1 * dartCycle 6)]
    have hval : ∀ x : Fin 6, ((e p).1 * dartCycle 6) x =
        pm6Fun p.1 p.2 (dartCycle 6 x) := fun x ↦ by
      simp [e, pm6Matching, Perm.mul_apply]
    simp [isTwoFace, hval]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.subtypeEquiv e heq_f),
    Fintype.card_subtype]
  exact hcount

/-- `T_1(3) = 20`: there are exactly `20` rooted orientable maps with `3` edges on the torus. -/
@[simp]
theorem rootedOrientableMapCount_one_three : rootedOrientableMapCount 1 3 = 20 := by
  classical
  have h := rootedOrientableMapCount_mul_autCard_eq 1 3
  let A := {σ : Perm (Fin 6) //
    (dartRibbonGraph 3 σ).vertexCount = 1 ∧ (dartRibbonGraph 3 σ).faceCount = 2}
  let B := {σ : Perm (Fin 6) //
    (dartRibbonGraph 3 σ).vertexCount = 2 ∧ (dartRibbonGraph 3 σ).faceCount = 1}
  have hA : Nat.card A = 80 := by
    have hhz := card_oneVertex_faceCount_eq_harerZagier (n := 3) (by decide) 2
    rw [card_perfectMatching6_twoFaces] at hhz
    simpa [A] using hhz
  have hAB : Nat.card A = Nat.card B := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun x : A ↦ (⟨x.1⁻¹ * dartEdgeInvolution 3, ?_, ?_⟩ : B)) ⟨?_, ?_⟩)
    · have hd : dartRibbonGraph 3 (x.1⁻¹ * dartEdgeInvolution 3) =
          (dartRibbonGraph 3 x.1).dual := by
        have hfp : (dartRibbonGraph 3 x.1).facePerm = x.1⁻¹ * dartEdgeInvolution 3 :=
          facePerm_dartRibbonGraph 3 x.1
        rw [← hfp]
        rfl
      rw [hd, RibbonGraph.vertexCount_dual]
      exact x.2.2
    · have hd : dartRibbonGraph 3 (x.1⁻¹ * dartEdgeInvolution 3) =
          (dartRibbonGraph 3 x.1).dual := by
        have hfp : (dartRibbonGraph 3 x.1).facePerm = x.1⁻¹ * dartEdgeInvolution 3 :=
          facePerm_dartRibbonGraph 3 x.1
        rw [← hfp]
        rfl
      rw [hd, RibbonGraph.faceCount_dual]
      exact x.2.1
    · intro x y hxy
      have hv := congrArg Subtype.val hxy
      have h1 : x.1⁻¹ = y.1⁻¹ := mul_right_cancel hv
      exact Subtype.ext (inv_injective h1)
    · rintro ⟨τ, hV, hF⟩
      let σ := dartEdgeInvolution 3 * τ⁻¹
      have hinv : σ⁻¹ * dartEdgeInvolution 3 = τ :=
        RootedOrientableMapClass.facePerm_dualInv_dart 3 τ
      have hd : dartRibbonGraph 3 τ = (dartRibbonGraph 3 σ).dual := by
        conv_lhs => rw [← hinv]
        rw [← facePerm_dartRibbonGraph]
        rfl
      refine ⟨⟨σ, ?_, ?_⟩, Subtype.ext hinv⟩
      · rw [hd, RibbonGraph.faceCount_dual] at hF; exact hF
      · rw [hd, RibbonGraph.vertexCount_dual] at hV; exact hV
  have hsum : Nat.card (A ⊕ B) =
      Nat.card {σ : Perm (Fin (2 * 3)) // IsCellularDartRotation 1 3 σ} := by
    let f : A ⊕ B → {σ : Perm (Fin (2 * 3)) // IsCellularDartRotation 1 3 σ} := Sum.elim
      (fun x ↦ ⟨x.1, (isCellularDartRotation_succ_iff 1 2 x.1).mpr
        ⟨isConnected_dartRibbonGraph_of_vertexCount_eq_one (by decide) x.2.1,
          by
            change (dartRibbonGraph 3 x.1).vertexCount +
                (dartRibbonGraph 3 x.1).faceCount + 2 * 1 = 3 + 2
            rw [x.2.1, x.2.2]⟩⟩)
      (fun y ↦ ⟨y.1, (isCellularDartRotation_succ_iff 1 2 y.1).mpr
        ⟨isConnected_dartRibbonGraph_of_faceCount_eq_one (by decide) y.2.2,
          by
            change (dartRibbonGraph 3 y.1).vertexCount +
                (dartRibbonGraph 3 y.1).faceCount + 2 * 1 = 3 + 2
            rw [y.2.1, y.2.2]⟩⟩)
    refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
    · rintro (x | y) (x' | y') heq
      · exact congrArg Sum.inl (Subtype.ext (by simpa [f] using congrArg Subtype.val heq))
      · have h1 := x.2.1; have h2 := y'.2.1
        have hv : x.1 = y'.1 := by simpa [f] using congrArg Subtype.val heq
        rw [hv] at h1; omega
      · have h1 := y.2.1; have h2 := x'.2.1
        have hv : y.1 = x'.1 := by simpa [f] using congrArg Subtype.val heq
        rw [hv] at h1; omega
      · exact congrArg Sum.inr (Subtype.ext (by simpa [f] using congrArg Subtype.val heq))
    · rintro ⟨σ, hσ⟩
      have _ : Nonempty (Fin (2 * 3)) := ⟨0⟩
      have hv : 0 < (dartRibbonGraph 3 σ).vertexCount := by
        rw [vertexCount_dartRibbonGraph]; exact Perm.orbitCount_pos σ
      have hf : 0 < (dartRibbonGraph 3 σ).faceCount := by
        rw [faceCount_dartRibbonGraph]; exact Perm.orbitCount_pos _
      rw [isCellularDartRotation_succ_iff] at hσ
      have hsum3 : (dartRibbonGraph 3 σ).vertexCount + (dartRibbonGraph 3 σ).faceCount + 2 * 1 =
          3 + 2 := hσ.2
      by_cases hV1 : (dartRibbonGraph 3 σ).vertexCount = 1
      · exact ⟨Sum.inl ⟨σ, hV1, by omega⟩, rfl⟩
      · exact ⟨Sum.inr ⟨σ, by omega, by omega⟩, rfl⟩
  rw [← hsum, Nat.card_sum, ← hAB, hA] at h
  have hpow : 2 ^ (3 - 1) * (3 - 1).factorial = 8 := by norm_num
  rw [hpow] at h
  omega

private def apply8 (t0 t1 t2 t3 t4 t5 t6 t7 x : Fin 8) : Fin 8 :=
  match x.1 with
  | 0 => t0 | 1 => t1 | 2 => t2 | 3 => t3
  | 4 => t4 | 5 => t5 | 6 => t6 | _ => t7

private lemma apply8_perm (τ : Perm (Fin 8)) (x : Fin 8) :
    apply8 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (τ 6) (τ 7) x = τ x := by
  fin_cases x <;> rfl

private def isCycleMin8 (t0 t1 t2 t3 t4 t5 t6 t7 x : Fin 8) : Bool :=
  let x1 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x
  let x2 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x1
  let x3 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x2
  let x4 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x3
  let x5 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x4
  let x6 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x5
  let x7 := apply8 t0 t1 t2 t3 t4 t5 t6 t7 x6
  decide (x ≤ x1 ∧ x ≤ x2 ∧ x ≤ x3 ∧ x ≤ x4 ∧ x ≤ x5 ∧ x ≤ x6 ∧ x ≤ x7)

private def orbitCount8Tuple (t0 t1 t2 t3 t4 t5 t6 t7 : Fin 8) : ℕ :=
  (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 0 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 1 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 2 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 3 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 4 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 5 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 6 then 1 else 0) +
    (if isCycleMin8 t0 t1 t2 t3 t4 t5 t6 t7 7 then 1 else 0)

private lemma orbitCount8Tuple_eq_orbitCount (τ : Perm (Fin 8)) :
    orbitCount8Tuple (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (τ 6) (τ 7) = orbitCount τ := by
  rw [orbitCount_fin_eq_card_filter_min, card_filter, Fin.sum_univ_eight]
  have hmin : ∀ x : Fin 8,
      isCycleMin8 (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (τ 6) (τ 7) x = true ↔
        ∀ k : Fin 8, x ≤ (τ ^ (k : ℕ)) x := fun x ↦ by
    simp only [isCycleMin8, apply8_perm, decide_eq_true_eq]
    refine ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ⟨k, hk⟩ ↦ ?_, fun h ↦
      ⟨by simpa using h 1, by simpa [pow_succ', Perm.mul_apply] using h 2,
        by simpa [pow_succ', Perm.mul_apply] using h 3,
        by simpa [pow_succ', Perm.mul_apply] using h 4,
        by simpa [pow_succ', Perm.mul_apply] using h 5,
        by simpa [pow_succ', Perm.mul_apply] using h 6,
        by simpa [pow_succ', Perm.mul_apply] using h 7⟩⟩
    match k with
    | 0 => simp
    | 1 => simpa using h1
    | 2 => simpa [pow_succ', Perm.mul_apply] using h2
    | 3 => simpa [pow_succ', Perm.mul_apply] using h3
    | 4 => simpa [pow_succ', Perm.mul_apply] using h4
    | 5 => simpa [pow_succ', Perm.mul_apply] using h5
    | 6 => simpa [pow_succ', Perm.mul_apply] using h6
    | 7 => simpa [pow_succ', Perm.mul_apply] using h7
  simp only [orbitCount8Tuple, ← hmin]

private def all8 (P : Fin 8 → Bool) : Bool :=
  P 0 && P 1 && P 2 && P 3 && P 4 && P 5 && P 6 && P 7

private lemma all8_eq_true {P : Fin 8 → Bool} : all8 P = true ↔ ∀ x : Fin 8, P x = true := by
  simp only [all8, Bool.and_eq_true]
  refine ⟨fun ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ x ↦ ?_,
    fun h ↦ ⟨⟨⟨⟨⟨⟨⟨h 0, h 1⟩, h 2⟩, h 3⟩, h 4⟩, h 5⟩, h 6⟩, h 7⟩⟩
  fin_cases x <;> assumption

private def pm8Fun (a : Fin 7) (b : Fin 5) (c : Fin 3) (x : Fin 8) : Fin 8 :=
  let i1 : Fin 8 := a.succ
  let s1 : List (Fin 8) := ([1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter fun y ↦ y ≠ i1
  let j0 := s1.headD 0
  let j1 := (s1.drop (b.1 + 1)).headD 0
  let s2 : List (Fin 8) := s1.filter fun y ↦ y ≠ j0 ∧ y ≠ j1
  let k0 := s2.headD 0
  let k1 := (s2.drop (c.1 + 1)).headD 0
  let s3 : List (Fin 8) := s2.filter fun y ↦ y ≠ k0 ∧ y ≠ k1
  let l0 := s3.headD 0
  let l1 := (s3.drop 1).headD 0
  if x = 0 then i1
  else if x = i1 then 0
  else if x = j0 then j1
  else if x = j1 then j0
  else if x = k0 then k1
  else if x = k1 then k0
  else if x = l0 then l1
  else l0

private lemma pm8Fun_invol (p : Fin 7 × Fin 5 × Fin 3) :
    Function.Involutive (pm8Fun p.1 p.2.1 p.2.2) := by
  have hall : ∀ q : Fin 7 × Fin 5 × Fin 3,
      all8 (fun x ↦ decide (pm8Fun q.1 q.2.1 q.2.2 (pm8Fun q.1 q.2.1 q.2.2 x) = x)) = true := by
    decide
  exact fun x ↦ decide_eq_true_eq.mp (all8_eq_true.mp (hall p) x)

private lemma pm8Fun_ne (p : Fin 7 × Fin 5 × Fin 3) (x : Fin 8) :
    pm8Fun p.1 p.2.1 p.2.2 x ≠ x := by
  have hall : ∀ q : Fin 7 × Fin 5 × Fin 3,
      all8 (fun y ↦ decide (pm8Fun q.1 q.2.1 q.2.2 y ≠ y)) = true := by
    decide
  exact decide_eq_true_eq.mp (all8_eq_true.mp (hall p) x)

private def pm8Matching (p : Fin 7 × Fin 5 × Fin 3) : PerfectMatching (Fin 8) :=
  PerfectMatching.ofInvolutive (pm8Fun_invol p) (pm8Fun_ne p)

private def pm8Decode (f : Fin 8 → Fin 8) : Fin 7 × Fin 5 × Fin 3 :=
  let i1 := f 0
  let a : Fin 7 := ⟨(i1.1 - 1) % 7, Nat.mod_lt _ (by decide)⟩
  let s1 : List (Fin 8) := ([1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).filter fun y ↦ y ≠ i1
  let j0 := s1.headD 0
  let j1 := f j0
  let b : Fin 5 := ⟨(s1.tail.idxOf j1) % 5, Nat.mod_lt _ (by decide)⟩
  let s2 : List (Fin 8) := s1.filter fun y ↦ y ≠ j0 ∧ y ≠ j1
  let k0 := s2.headD 0
  let k1 := f k0
  let c : Fin 3 := ⟨(s2.tail.idxOf k1) % 3, Nat.mod_lt _ (by decide)⟩
  (a, b, c)

private lemma pm8Decode_pm8Fun (p : Fin 7 × Fin 5 × Fin 3) :
    pm8Decode (pm8Fun p.1 p.2.1 p.2.2) = p := by
  revert p
  decide

private lemma card_perfectMatching8_oneFace :
    Nat.card {m : PerfectMatching (Fin 8) // orbitCount (m.1 * dartCycle 8) = 1} = 21 := by
  classical
  let isOneFace : Fin 7 × Fin 5 × Fin 3 → Bool := fun p ↦
    let f := pm8Fun p.1 p.2.1 p.2.2
    let τ (x : Fin 8) := f (dartCycle 8 x)
    decide (orbitCount8Tuple (τ 0) (τ 1) (τ 2) (τ 3) (τ 4) (τ 5) (τ 6) (τ 7) = 1)
  have hcount : (univ.filter fun p : Fin 7 × Fin 5 × Fin 3 ↦ isOneFace p = true).card = 21 := by
    decide
  have hinj : Function.Injective pm8Matching := by
    intro p q hpq
    have hfun : pm8Fun p.1 p.2.1 p.2.2 = pm8Fun q.1 q.2.1 q.2.2 := by
      ext x
      exact congrArg Fin.val
        (by simpa [pm8Matching] using congrArg (fun m : PerfectMatching _ ↦ m.1 x) hpq)
    simpa [pm8Decode_pm8Fun] using congrArg pm8Decode hfun
  have hcard105 : Fintype.card (PerfectMatching (Fin 8)) = 105 := by
    rw [card_perfectMatching (Fin 8) (show Fintype.card (Fin 8) = 2 * 4 from rfl)]
    decide
  have hbij : Function.Bijective pm8Matching :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨hinj, by simp [Fintype.card_prod, Fintype.card_fin, hcard105]⟩
  let e := Equiv.ofBijective pm8Matching hbij
  have heq_f : ∀ p : Fin 7 × Fin 5 × Fin 3,
      isOneFace p = true ↔ orbitCount ((e p).1 * dartCycle 8) = 1 := fun p ↦ by
    rw [← orbitCount8Tuple_eq_orbitCount ((e p).1 * dartCycle 8)]
    have hval : ∀ x : Fin 8, ((e p).1 * dartCycle 8) x =
        pm8Fun p.1 p.2.1 p.2.2 (dartCycle 8 x) := fun x ↦ by
      simp [e, pm8Matching, Perm.mul_apply]
    simp [isOneFace, hval]
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.subtypeEquiv e heq_f),
    Fintype.card_subtype]
  exact hcount

/-- `T_2(4) = 21`: there are exactly `21` rooted orientable maps with `4` edges on the genus-`2`
surface (Harer–Zagier / Canfield octagon-gluing count). -/
@[simp]
theorem rootedOrientableMapCount_two_four : rootedOrientableMapCount 2 4 = 21 := by
  have h := rootedOrientableMapCount_mul_autCard_eq 2 4
  have hhz := card_oneVertex_faceCount_eq_harerZagier (n := 4) (by decide) 1
  rw [card_perfectMatching8_oneFace] at hhz
  have heq : {σ : Perm (Fin (2 * 4)) // IsCellularDartRotation 2 4 σ} =
      {σ : Perm (Fin (2 * 4)) //
        (dartRibbonGraph 4 σ).vertexCount = 1 ∧ (dartRibbonGraph 4 σ).faceCount = 1} := by
    congr 1
    ext σ
    rw [isCellularDartRotation_succ_iff]
    change (dartRibbonGraph 4 σ).IsConnected ∧
      (dartRibbonGraph 4 σ).vertexCount + (dartRibbonGraph 4 σ).faceCount + 2 * 2 = 4 + 2 ↔
      (dartRibbonGraph 4 σ).vertexCount = 1 ∧ (dartRibbonGraph 4 σ).faceCount = 1
    constructor
    · rintro ⟨_, hsum⟩
      have _ : Nonempty (Fin (2 * 4)) := ⟨0⟩
      have hv : 0 < (dartRibbonGraph 4 σ).vertexCount := by
        rw [vertexCount_dartRibbonGraph]; exact Perm.orbitCount_pos σ
      have hf : 0 < (dartRibbonGraph 4 σ).faceCount := by
        rw [faceCount_dartRibbonGraph]; exact Perm.orbitCount_pos _
      omega
    · rintro ⟨hv, hf⟩
      exact ⟨isConnected_dartRibbonGraph_of_vertexCount_eq_one (by decide) hv, by omega⟩
  rw [heq, hhz] at h
  have hpow : 0 < 2 ^ (4 - 1) * (4 - 1).factorial := by positivity
  exact Nat.eq_of_mul_eq_mul_right hpow h

end SmallEdgeEnumerations

/-! ### 3. Disconnected and Non-Cellular Bouquet Sharpness Counterexamples -/

section SharpnessCounterexamples

/-- The disconnected `2`-edge map `dartRibbonGraph 2 1` is not connected. -/
theorem not_isConnected_dartRibbonGraph_two_one : ¬ (dartRibbonGraph 2 1).IsConnected := by
  rw [isConnected_dartRibbonGraph_two_iff]
  decide

/-- `dartRibbonGraph 2 1` has `4` vertices. -/
theorem vertexCount_dartRibbonGraph_two_one : (dartRibbonGraph 2 1).vertexCount = 4 := by
  rw [vertexCount_dartRibbonGraph, orbitCount_one, Nat.card_fin]

/-- `dartRibbonGraph 2 1` has `2` edges. -/
theorem edgeCount_dartRibbonGraph_two_one : (dartRibbonGraph 2 1).edgeCount = 2 :=
  edgeCount_dartRibbonGraph 2 1

/-- `dartRibbonGraph 2 1` has `2` faces. -/
theorem faceCount_dartRibbonGraph_two_one : (dartRibbonGraph 2 1).faceCount = 2 := by
  rw [faceCount_dartRibbonGraph, mul_one]
  change orbitCount (dartRibbonGraph 2 1).edgeRev = 2
  rw [← (dartRibbonGraph 2 1).edgeCount_eq_orbitCount, edgeCount_dartRibbonGraph]

/-- `dartRibbonGraph 2 1` has Euler characteristic `4 > 2`. -/
theorem eulerChar_dartRibbonGraph_two_one : (dartRibbonGraph 2 1).eulerChar = 4 := by
  rw [RibbonGraph.eulerChar_def, vertexCount_dartRibbonGraph_two_one,
    edgeCount_dartRibbonGraph_two_one, faceCount_dartRibbonGraph_two_one]
  rfl

/-- `dartRibbonGraph 2 1` has truncated combinatorial genus `0`. -/
theorem genus_dartRibbonGraph_two_one : (dartRibbonGraph 2 1).genus = 0 := by
  rw [RibbonGraph.genus_def, eulerChar_dartRibbonGraph_two_one]
  rfl

/-- Non-identity root-preserving automorphism `(2 3)` of the disconnected pointed ribbon graph
`pointedDartRibbonGraph (by decide : 0 < 2) 1`, showing connectedness is essential for
`PointedRibbonGraph.aut_eq_refl`. -/
@[expose] def disconnectedTwoEdgePointedAut :
    (pointedDartRibbonGraph (by decide : 0 < 2) 1).Iso
      (pointedDartRibbonGraph (by decide : 0 < 2) 1) where
  toIso :=
    { dart := Equiv.swap (2 : Fin (2 * 2)) (3 : Fin (2 * 2))
      map_rot := fun _ ↦ rfl
      map_edgeRev := fun d ↦ by
        change Equiv.swap (2 : Fin 4) 3 (dartEdgeInvolution 2 d) =
          dartEdgeInvolution 2 (Equiv.swap (2 : Fin 4) 3 d)
        fin_cases d <;> decide }
  map_root := by
    change Equiv.swap (2 : Fin 4) 3 (0 : Fin 4) = (0 : Fin 4)
    decide

/-- `disconnectedTwoEdgePointedAut` is not the identity pointed isomorphism. -/
theorem disconnectedTwoEdgePointedAut_ne_refl :
    disconnectedTwoEdgePointedAut ≠
      PointedRibbonGraph.Iso.refl (pointedDartRibbonGraph (by decide : 0 < 2) 1) := by
  intro h
  have h2 := congrArg (fun f : (pointedDartRibbonGraph (by decide : 0 < 2) 1).Iso _ ↦
    f.toIso.dart (2 : Fin 4)) h
  have hL : disconnectedTwoEdgePointedAut.toIso.dart (2 : Fin 4) = (3 : Fin 4) := by
    change Equiv.swap (2 : Fin 4) 3 (2 : Fin 4) = (3 : Fin 4)
    decide
  have hR : (PointedRibbonGraph.Iso.refl
      (pointedDartRibbonGraph (by decide : 0 < 2) 1)).toIso.dart (2 : Fin 4) = (2 : Fin 4) := by
    rw [PointedRibbonGraph.Iso.refl_toIso]
    exact RibbonGraph.Iso.refl_dart_apply (M := (pointedDartRibbonGraph (by decide : 0 < 2) 1).map)
      (⟨2, by decide⟩ : Fin 4)
  rw [hL, hR] at h2
  exact (by decide : (3 : Fin 4) ≠ (2 : Fin 4)) h2

/-- The non-interleaved `4`-cycle `(0 1 2 3)` on `Fin 4` (planar `2`-loop bouquet). -/
@[expose] def planarFourCycleRotation : Perm (Fin (2 * 2)) :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3

/-- The interleaved `4`-cycle `(0 2 1 3)` on `Fin 4` (unicellular toroidal `2`-loop bouquet). -/
@[expose] def torusTwoLoopRotation : Perm (Fin (2 * 2)) :=
  Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3

/-- `planarFourCycleRotation` has `1` vertex. -/
theorem vertexCount_planarFourCycleRotation :
    (dartRibbonGraph 2 planarFourCycleRotation).vertexCount = 1 := by
  rw [vertexCount_dartRibbonGraph, ← orbitCount4_eq_orbitCount]
  decide

/-- `planarFourCycleRotation` has `3` faces. -/
theorem faceCount_planarFourCycleRotation :
    (dartRibbonGraph 2 planarFourCycleRotation).faceCount = 3 := by
  rw [faceCount_dartRibbonGraph, ← orbitCount4_eq_orbitCount]
  decide

/-- `planarFourCycleRotation` has genus `0`. -/
theorem genus_planarFourCycleRotation :
    (dartRibbonGraph 2 planarFourCycleRotation).genus = 0 := by
  rw [RibbonGraph.genus_def, RibbonGraph.eulerChar_def, vertexCount_planarFourCycleRotation,
    edgeCount_dartRibbonGraph, faceCount_planarFourCycleRotation]
  rfl

/-- `planarFourCycleRotation` fails `IsCellularDartRotation 1 2`. -/
theorem not_isCellularDartRotation_one_planarFourCycle :
    ¬ IsCellularDartRotation 1 2 planarFourCycleRotation := by
  rw [← isCellDartRot2b_eq_true_iff]
  decide

/-- `torusTwoLoopRotation` has `1` vertex. -/
theorem vertexCount_torusTwoLoopRotation :
    (dartRibbonGraph 2 torusTwoLoopRotation).vertexCount = 1 := by
  rw [vertexCount_dartRibbonGraph, ← orbitCount4_eq_orbitCount]
  decide

/-- `torusTwoLoopRotation` has `1` face. -/
theorem faceCount_torusTwoLoopRotation :
    (dartRibbonGraph 2 torusTwoLoopRotation).faceCount = 1 := by
  rw [faceCount_dartRibbonGraph, ← orbitCount4_eq_orbitCount]
  decide

/-- `torusTwoLoopRotation` satisfies `IsCellularDartRotation 1 2`. -/
theorem isCellularDartRotation_one_torusTwoLoop :
    IsCellularDartRotation 1 2 torusTwoLoopRotation := by
  rw [← isCellDartRot2b_eq_true_iff]
  decide

end SharpnessCounterexamples

end PaperLib.RootedMap
