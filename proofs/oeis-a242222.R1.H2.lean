import OMAReductions.R_oeis_a242222_R1

-- Step oeis-a242222.R1.H2: hypothesis H2 of reduction oeis-a242222.R1
-- Credit: @sbkoth
-- H2 is an exact identity: Möbius inversion over the divisors of N = p - 1, together with
-- ∑_{d ∣ N} μ(d)/d = φ(N)/N (which cancels the `C 1` terms).

namespace OMA.Sol_oeis_a242222_R1_H2

open Finset
open scoped Classical

/-- `∑_{d ∣ n} μ d = [n = 1]` over `ℝ`. -/
theorem sum_moebius_real (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
  simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
  have h' := congrArg (fun z : ℤ => (z : ℝ)) h
  simp only [Int.cast_sum] at h'
  rw [h']
  split_ifs <;> simp

/-- `∑_{d ∣ n} μ(d)/d = φ(n)/n`. -/
theorem sum_moebius_div (n : ℕ) (hn : 0 < n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) / d) = (n.totient : ℝ) / n := by
  have key := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
    (f := fun k => (k.totient : ℝ)) (g := fun k => (k : ℝ))).mp
    (fun k _ => by exact_mod_cast Nat.sum_totient k) n hn
  rw [Nat.sum_divisorsAntidiagonal (fun a b => (ArithmeticFunction.moebius a : ℝ) * (b : ℝ))] at key
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← key, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [Nat.cast_div hdn hd0]
  field_simp

/-- Pointwise Möbius identity for primitive roots. -/
theorem prim_indicator {M : Type*} [CommMonoid M] (x : M) (N : ℕ) (hN : 0 < N) :
    (if IsPrimitiveRoot x N then (1 : ℝ) else 0) =
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * (if x ^ (N / d) = 1 then 1 else 0) := by
  classical
  by_cases hx : x ^ N = 1
  · set o := orderOf x with ho
    have hoN : o ∣ N := orderOf_dvd_of_pow_eq_one hx
    have hopos : 0 < o := Nat.pos_of_dvd_of_pos hoN hN |> fun _ =>
      orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨N, hN, hx⟩)
    have hiff : ∀ d ∈ N.divisors, (x ^ (N / d) = 1 ↔ d ∣ N / o) := by
      intro d hd
      have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
      rw [← orderOf_dvd_iff_pow_eq_one, ← ho, Nat.dvd_div_iff_mul_dvd hdN,
        Nat.dvd_div_iff_mul_dvd hoN, mul_comm]
    have hrw : ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * (if x ^ (N / d) = 1 then 1 else 0)
        = ∑ d ∈ N.divisors, (if d ∣ N / o then (ArithmeticFunction.moebius d : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [if_congr (hiff d hd) rfl rfl]
      split_ifs <;> simp
    rw [hrw, ← Finset.sum_filter]
    have hfilt : N.divisors.filter (· ∣ N / o) = (N / o).divisors := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨_, _⟩, h⟩
        exact ⟨h, (Nat.div_pos (Nat.le_of_dvd hN hoN) hopos).ne'⟩
      · rintro ⟨h, h0⟩
        exact ⟨⟨h.trans (Nat.div_dvd_of_dvd hoN), hN.ne'⟩, h⟩
    rw [hfilt, sum_moebius_real, IsPrimitiveRoot.iff_orderOf, ← ho]
    have : (N / o = 1 ↔ o = N) := by
      constructor
      · intro h
        have := Nat.div_mul_cancel hoN
        rw [h, one_mul] at this
        exact this
      · rintro rfl; exact Nat.div_self hopos
    simp only [this]
    split_ifs <;> rfl
  · have hl : ¬ IsPrimitiveRoot x N := fun h => hx h.pow_eq_one
    rw [if_neg hl]
    symm
    refine Finset.sum_eq_zero fun d hd => ?_
    have hdN : d ∣ N := Nat.dvd_of_mem_divisors hd
    have : ¬ x ^ (N / d) = 1 := by
      intro h
      apply hx
      rw [← Nat.div_mul_cancel hdN, pow_mul, h, one_pow]
    simp [this]

end OMA.Sol_oeis_a242222_R1_H2

open scoped Classical in
open OMA.Sol_oeis_a242222_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a242222_R1.H2 := by
  classical
  intro p hp Q f N C
  have hN : 0 < N := Nat.sub_pos_of_lt hp.one_lt
  have hcard : ∀ (P : ℕ → Prop) [DecidablePred P],
      ((Q.filter P).card : ℝ) = ∑ q ∈ Q, (if P q then (1 : ℝ) else 0) := by
    intro P _
    rw [Finset.card_filter]; push_cast; rfl
  have hmain : ((Q.filter fun q => IsPrimitiveRoot (f q) N).card : ℝ) =
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * C d := by
    rw [hcard]
    simp only [C, hcard, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => by convert prim_indicator (f q) N hN
  rw [hmain]
  have hsplit : ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * (C d - C 1 / d) =
      ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) * C d -
        C 1 * ∑ d ∈ N.divisors, (ArithmeticFunction.moebius d : ℝ) / d := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  rw [hsplit, sum_moebius_div N hN]
  ring
