module
public import Clique32Rows

/-! A small necessary test for membership in the row table. A hit is
allowed to be a false positive. Exhaustiveness uses only the forward
implication from row membership. -/

@[expose] public section
namespace ThreeWeight.General.Clique32
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

private def bank0 : ℕ := 0x64044009821971028191068300a6405022885404080022046870a90cb051686c13340be633244e64b04860812830110c22d001200005855250a48a60b00249255044f0a0c8d190083ca419a12e0711d2090442c0a8a97010008000006010b021445200000808102912a901401401204010a456098c88d0210248411100f032aa79170900941b6dbe472cd24c0110402ba0715550462902c3662a944cf70b849b04680099054ad2d0ee29008200001022220804004208101500e0002840830020404060020804002010100d86920440100141460288024000000001024000a80614010000800c06488888d021080010010040203810a10940108a2410d529920b040040240142a989c81000004113632aa20644144124100b08004019037210e267041049f4138d2e424c90ca09044013a121000002881643642e904ca08a8c03104a0810874806428c0360228844110260010046901001000200003209080a00100620020091920128821181aa021003090242c6a8817c44b88478543920b293402600e89558a5890c11102701402a30b01100d00240109482200104524488aa06102900b0810030123001c0444411040201001000811102009200001090081010200010000002050000082100051000001000600010000000000000000000050000000040200080000008062001000408040008084400a24005082200a1200

private def bank1 : ℕ := 0x184200c9f2407600b248248500000ba8e1481e0146cc360d20d18924e60811e04044ba8c42e0914103083e8054449c400824c04891422080d280b440a0419a00124104000a2878c15990880cc2341044010020821802062ac8164444049061060922081544a4c42e86b107ae40088831009641aac57900174803440a605020910698215b6455500ba48240010cb74b9ad5205000e48b6822011939b648a30042c48830800200101829a04a01440040100824000930000001200044300012000100104024280348b690180000080084040880042d801042b60100000800460032449081570006608801120483483200008013228460090011411880c30490450020028811c426408a8e210512e108ac138097418ac4f923946080b102201320044492e12a60831122802200012e014f10a0004891908a00020811293040010013410050080820005091000a01b40048400020824011222841ba084040805102b8a48014708908bac311dd91b0096800002d5020441226034c9840020004047827804d831013c800208001002484220318036c1020402000c40420002c01600254000680040001002c106000440000100000000024000400000046000402000001000000000004124600000000000008400000000012400000812000c000008244002000020080c1640022082a804608244000018488225888811608c58114002

private def bank2 : ℕ := 0x8702008811180240c4c608c581c823149028085a01a0d138750280e08928005600f0024800808928c74c02847c0084403b2221010800e24e0a60cf08210001020401074c9030013041405174da488003406711e819029861280849442028124410301c004248166018414010332028419a00e12c40000a0100643902000082000244011019006028bf06814014008128804006008306d38180280b06114208e46380006808200116da8418198640224419039290020b1e0080d8b20049040c05c1400130b62001c818880380c00304c1011852950030b04c42c0300906401041194043b020210c01040c33060200c486804030220f00800c928021100408124000300b80c041080009401410208010031613c10c01010069000852a000100c00404402804b142a202c1100088146023100000a020400c00224022082000806041440080f00407070060108000c031082a00684840008106210004100c00020040220042407000220e4024042800004200008bc00c000100100240018070001602c00c124200a0180c0202f80000436024028400401008020100209014008001c00608cb0058010c08238811088fe1420453052021040c14c908c86c008420ac028488800013419ca0390820001a0f454c1900370061409c8d010c600046400c0030a320006508c0c1b882117ea000dd8bc100308a06518414105062008

private def hit (x : ℕ) : Bool :=
  (bank0 >>> (x % 4093)) % 2 == 1 &&
  (bank1 >>> (x % 4091)) % 2 == 1 &&
  (bank2 >>> (x % 4079)) % 2 == 1

private theorem hit_of_valid {r : ℕ} (hr : Valid r) : hit r = true := by
  have checked : rows.all hit = true := by decide +kernel
  exact List.all_eq_true.mp checked r (mem_rows hr)

private def near (a : ℕ) : List ℕ :=
  rows.filter fun b => hit (a ^^^ b)

private def candidates (a b : ℕ) : List ℕ :=
  (near a).filter fun c =>
    decide (b < c) && hit (b ^^^ c) && hit (1023 ^^^ a ^^^ b ^^^ c)

private def finalStep (a b : ℕ) (vs : List ℕ) : Bool :=
  vs.all fun c => vs.all fun d =>
    let e := 1023 ^^^ a ^^^ b ^^^ c ^^^ d
    !(decide (c < d) && decide (d < e) && vs.contains e) ||
      solutions.contains (a,b,c,d,e)

private def inspect (a : ℕ) : Bool :=
  (near a).all fun b => finalStep a b (candidates a b)

private theorem adjacent {a b : ℕ} (hb : Valid b) (hab : Valid (a ^^^ b)) :
    b ∈ near a := List.mem_filter.mpr ⟨mem_rows hb, hit_of_valid hab⟩

private theorem complement {x y : ℕ} (h : x ^^^ y = 1023) : 1023 ^^^ x = y := by
  rw [← h, Nat.xor_comm x y, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

private theorem select {a b c d e : ℕ} (hs : a ^^^ b ^^^ c ^^^ d ^^^ e = 1023)
    (hc : c ∈ near a) (hbc : b < c) (h₁ : Valid (b ^^^ c)) (h₂ : Valid (d ^^^ e)) :
    c ∈ candidates a b := by
  have eq : 1023 ^^^ a ^^^ b ^^^ c = d ^^^ e := by
    rw [Nat.xor_assoc 1023 a b, Nat.xor_assoc 1023]
    apply complement
    rw [← Nat.xor_assoc]
    exact hs
  exact List.mem_filter.mpr ⟨hc, by simp only [eq, hit_of_valid h₁, hit_of_valid h₂,
    decide_eq_true hbc, Bool.and_self]⟩

private theorem finalStep_sound {a b c d e : ℕ} {vs : List ℕ}
    (h : finalStep a b vs = true) (hc : c ∈ vs) (hd : d ∈ vs) (he : e ∈ vs)
    (hcd : c < d) (hde : d < e) (hs : a ^^^ b ^^^ c ^^^ d ^^^ e = 1023) :
    (a,b,c,d,e) ∈ solutions := by
  have eq : 1023 ^^^ a ^^^ b ^^^ c ^^^ d = e := by
    rw [Nat.xor_assoc 1023 a b, Nat.xor_assoc 1023, Nat.xor_assoc 1023]
    apply complement
    exact hs
  have hh := List.all_eq_true.mp (List.all_eq_true.mp h c hc) d hd
  have hmem := List.contains_iff_mem.mpr he
  simpa only [eq, hmem, decide_eq_true hcd, decide_eq_true hde, Bool.and_self,
    Bool.not_true, Bool.false_or, List.contains_iff_mem] using hh

private theorem centers_checked : reps.all inspect = true := by
  have h0 : inspect 15737 = true := by decide +kernel
  have h1 : inspect 16057 = true := by decide +kernel
  have h2 : inspect 23925 = true := by decide +kernel
  have h3 : inspect 24028 = true := by decide +kernel
  have h4 : inspect 24378 = true := by decide +kernel
  have h5 : inspect 24492 = true := by decide +kernel
  have h6 : inspect 28028 = true := by decide +kernel
  have h7 : inspect 28138 = true := by decide +kernel
  have h8 : inspect 28570 = true := by decide +kernel
  have h9 : inspect 30067 = true := by decide +kernel
  have h10 : inspect 30170 = true := by decide +kernel
  have h11 : inspect 30704 = true := by decide +kernel
  have h12 : inspect 31450 = true := by decide +kernel
  have h13 : inspect 55676 = true := by decide +kernel
  simp only [reps, List.all_cons, List.all_nil, Bool.true_and,
    h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13]

/-- All normalized five-row configurations surviving the specified constraints
are in the twelve-element table. Only the four non-anchor rows are ordered. -/
theorem complete {a b c d e : ℕ} (ha : a ∈ reps)
    (hbc : b < c) (hcd : c < d) (hde : d < e)
    (hs : a ^^^ b ^^^ c ^^^ d ^^^ e = 1023)
    (hb : Valid b) (hc : Valid c) (hd : Valid d) (he : Valid e)
    (hab : Valid (a ^^^ b)) (hac : Valid (a ^^^ c)) (had : Valid (a ^^^ d)) (hae : Valid (a ^^^ e))
    (hbc' : Valid (b ^^^ c)) (hbd : Valid (b ^^^ d)) (hbe : Valid (b ^^^ e))
    (hcd' : Valid (c ^^^ d)) (hce : Valid (c ^^^ e)) (hde' : Valid (d ^^^ e)) :
    (a,b,c,d,e) ∈ solutions := by
  have h := List.all_eq_true.mp centers_checked a ha
  have h₁ : a ^^^ b ^^^ d ^^^ c ^^^ e = 1023 := by rw [← hs]; ac_rfl
  have h₂ : a ^^^ b ^^^ e ^^^ c ^^^ d = 1023 := by rw [← hs]; ac_rfl
  have ht := List.all_eq_true.mp h b (adjacent hb hab)
  have hbd' := Nat.lt_trans hbc hcd
  exact finalStep_sound ht
    (select hs (adjacent hc hac) hbc hbc' hde')
    (select h₁ (adjacent hd had) hbd' hbd hce)
    (select h₂ (adjacent he hae) (Nat.lt_trans hbd' hde) hbe hcd')
    hcd hde hs

end ThreeWeight.General.Clique32
