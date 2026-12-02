.PHONY: check html clean

check:
	agda +RTS -M2G -RTS src/Jet/Theorems.agda

html:
	{ \
		echo "module Everything where"; \
		find src -name '*.agda' ! -name 'Everything.agda' | sort | sed 's|^src/||; s|\.agda$$||; s|/|.|g; s|^|import |'; \
	} > src/Everything.agda
	agda +RTS -M2G -RTS --html --html-dir=html src/Everything.agda

clean:
	rm -rf html src/Everything.agda
